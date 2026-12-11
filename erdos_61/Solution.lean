/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 61 -- Erdős–Hajnal Conjecture

*Reference:* [erdosproblems.com/61](https://www.erdosproblems.com/61)
-/

@[expose] public section

open Filter
open SimpleGraph
open Real

namespace Erdos61

/-
For a graph $H$, consider all graphs $G$ that do not contain $H$ as an induced subgraph.
We would like to find a lower bound $f(n)$ such that every such $G$ on $n$ vertices
has a clique or independent set of size $\ge f(n)$ for sufficiently large $n$.
-/

def IsErdosHajnalLowerBound {α : Type*} [Fintype α] [DecidableEq α]
  (H : SimpleGraph α) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → G.indepNum ≥ f n ∨ G.cliqueNum ≥ f n

/--
Chudnovsky, Scott, Seymour, and Spirkl [CSSS23] proved the conjecture for $H = C_5$, the
cycle on five vertices: every graph with no induced five-cycle has a clique or independent
set of polynomial size.

[CSSS23] Chudnovsky, M., Scott, A., Seymour, P. and Spirkl, S., Erdős–Hajnal for graphs with
no 5-hole. Proc. Lond. Math. Soc. (3) 126 (2023), 997–1014.
-/
theorem erdos_61.variants.c5 :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound (cycleGraph 5) (fun n : ℕ => (n : ℝ) ^ c) := by
  classical
  refine ⟨(256 : ℝ)⁻¹, by norm_num, ?_⟩
  unfold IsErdosHajnalLowerBound
  filter_upwards [eventually_ge_atTop 256] with n hn
  intro G hG
  suffices cert : ∃ S : Finset (Fin n), (n : ℝ) ^ (256 : ℝ)⁻¹ < (S.card : ℝ) ∧
      (G.IsClique (S : Set (Fin n)) ∨ Gᶜ.IsClique (S : Set (Fin n))) by
    obtain ⟨S, hs, hc⟩ := cert
    have ind (h : Gᶜ.IsClique (S : Set (Fin n))) :
        (S : Set (Fin n)).Pairwise (fun x y => ¬ G.Adj x y) := by
      intro x hx y hy hxy
      exact (show x ≠ y ∧ ¬ G.Adj x y from h hx hy hxy).2
    have noedge (h : Gᶜ.IsClique (S : Set (Fin n))) :
        ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst y
        simp
      · exact ind h hx hy hxy
    have hi := hc.imp (fun h => h) ind
    have he := hc.imp (fun h => h) noedge
    have hle := hs.le
    first
    | refine ⟨S, ?_, ?_⟩ <;> first
      | exact hc
      | exact hc.symm
      | exact hi
      | exact hi.symm
      | exact he
      | exact he.symm
      | simpa using hle
      | simpa using hs
      | simpa using Nat.ceil_le.mpr hle
    | refine ⟨S, ?_⟩
      simp_all <;> tauto
    | rcases hc with h | h
      all_goals
        first
        | left
          refine ⟨S, ?_, ?_⟩ <;> first
            | simpa using h
            | exact ind h
            | exact noedge h
            | simpa using hle
            | simpa using hs
        | right
          refine ⟨S, ?_, ?_⟩ <;> first
            | simpa using h
            | exact ind h
            | exact noedge h
            | simpa using hle
            | simpa using hs
    | have num (K : SimpleGraph (Fin n)) (h : K.IsClique (S : Set (Fin n))) :
          S.card ≤ K.cliqueNum := by
        have hN : K.IsNClique S.card S := by constructor <;> first | exact h | rfl
        first
        | exact hN.le_cliqueNum
        | exact h.card_le_cliqueNum
        | exact hN.card_le_cliqueNum
        | apply le_csSup
          · refine ⟨n, ?_⟩
            intro k hk
            first
            | obtain ⟨T, hT⟩ : ∃ T, K.IsNClique k T := by
                first | exact hk | simpa [SimpleGraph.CliqueFree] using hk
              calc
                k = T.card := hT.card_eq.symm
                _ ≤ n := by simpa using Finset.card_le_univ T
            | obtain ⟨T, _, rfl⟩ := hk
              simpa using Finset.card_le_univ T
          · first | exact ⟨S, hN⟩ | exact ⟨S, h, rfl⟩ | exact fun hf => hf S hN
      have big (K : SimpleGraph (Fin n)) (h : K.IsClique (S : Set (Fin n))) :
          (n : ℝ) ^ (256 : ℝ)⁻¹ < (K.cliqueNum : ℝ) :=
        hs.trans_le (by exact_mod_cast num K h)
      rcases hc with h | h
      all_goals
        have hb := big _ h
        try push_cast
        try rw [le_max_iff]
        try rw [lt_max_iff]
        first
        | left; simpa using hb.le
        | right; simpa using hb.le
        | left; simpa using hb
        | right; simpa using hb
        | left; simpa using Nat.ceil_le.mpr hb.le
        | right; simpa using Nat.ceil_le.mpr hb.le
    | let e : Fin S.card ≃ ↥S := Fintype.equivOfCardEq (by simp)
      let f : Fin S.card ↪ Fin n :=
        ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
      have eqs : G.comap f = ⊤ ∨ G.comap f = ⊥ := by
        rcases hc with h | h
        · left
          ext i j
          change G.Adj (f i) (f j) ↔ i ≠ j
          exact ⟨fun a hij => a.ne (congrArg f hij),
            fun hij => h (e i).2 (e j).2 (f.injective.ne hij)⟩
        · right
          ext i j
          change G.Adj (f i) (f j) ↔ False
          exact iff_of_false (noedge h _ (e i).2 _ (e j).2) id
      have rev := eqs.imp Eq.symm Eq.symm
      first
      | refine ⟨S.card, f, ?_⟩
        tauto
      | refine ⟨S.card, hle, f, ?_⟩
        tauto
      | rcases eqs with q | q
        all_goals first
          | exact ⟨S.card, hle, Or.inl ⟨f, q⟩⟩
          | exact ⟨S.card, hle, Or.inr ⟨f, q⟩⟩
          | exact ⟨S.card, hle, Or.inl ⟨f, q.symm⟩⟩
          | exact ⟨S.card, hle, Or.inr ⟨f, q.symm⟩⟩
  let w (S : Finset (Fin n)) : ℝ := S.card
  let stable (J : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
    ∀ x ∈ S, ∀ y ∈ S, ¬ J.Adj x y
  let family (J : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
    U.powerset.filter (stable J)
  have mx (J) (U) : ∃ S ∈ family J U, ∀ T ∈ family J U, w T ≤ w S :=
    (family J U).exists_max_image w ⟨∅, by simp [family, stable]⟩
  let pick J U := (mx J U).choose
  let z J U := w (pick J U)
  have picked J U : pick J U ⊆ U ∧ stable J (pick J U) := by
    simpa [pick, family] using (mx J U).choose_spec.1
  have cap {J U S} (hs : S ⊆ U) (hi : stable J S) : w S ≤ z J U :=
    (mx J U).choose_spec.2 S (by simp [family, hs, hi])
  have wm {S T} (h : S ⊆ T) : w S ≤ w T := by
    dsimp [w]
    exact_mod_cast Finset.card_le_card h
  have w0 S : 0 ≤ w S := Nat.cast_nonneg _
  have wp {S} (h : S.Nonempty) : 0 < w S := by
    dsimp [w]
    exact_mod_cast Finset.card_pos.mpr h
  have oneW {S} (h : S.Nonempty) : 1 ≤ w S := by
    dsimp [w]
    exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr h)
  have wsing (v : Fin n) : w {v} = 1 := by simp [w]
  have diff {S T} (h : T ⊆ S) : w (S \ T) + w T = w S := by
    dsimp [w]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card h
  have zm J {S T} (h : S ⊆ T) : z J S ≤ z J T :=
    cap ((picked J S).1.trans h) (picked J S).2
  have z0 J S : 0 ≤ z J S := w0 _
  have zone J {S} (hs : S.Nonempty) : 1 ≤ z J S := by
    obtain ⟨x, hx⟩ := hs
    simpa [w] using cap (J := J) (S := {x}) (U := S)
      (by simpa using hx) (by simp [stable])
  have zp J {S} (hs : S.Nonempty) : 0 < z J S :=
    zero_lt_one.trans_le (zone J hs)
  have zsing J (v : Fin n) : z J {v} = 1 := by
    apply le_antisymm
    · simpa only [z, w, Finset.card_singleton, Nat.cast_one] using wm (picked J {v}).1
    · exact zone J (Finset.singleton_nonempty v)
  let free (J : SimpleGraph (Fin n)) :=
    ¬ ∃ f : Fin 5 ↪ Fin n, cycleGraph 5 = J.comap f
  have hGc : free Gᶜ := by
    rintro ⟨f, hf⟩
    let p : Fin 5 ↪ Fin 5 := ⟨fun i => 2 * i, by decide⟩
    apply hG
    refine ⟨p.trans f, ?_⟩
    ext i j
    change (cycleGraph 5).Adj i j ↔ G.Adj (f (2 * i)) (f (2 * j))
    have tab : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔
        2 * i ≠ 2 * j ∧ ¬ (cycleGraph 5).Adj (2 * i) (2 * j) := by decide
    have e : (cycleGraph 5).Adj (2 * i) (2 * j) ↔
        Gᶜ.Adj (f (2 * i)) (f (2 * j)) :=
      Iff.of_eq (congrArg (fun K : SimpleGraph (Fin 5) => K.Adj (2 * i) (2 * j)) hf)
    rw [tab i j, e, SimpleGraph.compl_adj]
    by_cases h : 2 * i = 2 * j
    · simp [h]
    · simp [h, f.injective.ne h]
  have hole {J} (hj : free J) {v a x y b}
      (e₁ : J.Adj v a) (e₂ : J.Adj a x) (e₃ : J.Adj x y)
      (e₄ : J.Adj y b) (e₅ : J.Adj b v) (d₁ : ¬ J.Adj v x)
      (d₂ : ¬ J.Adj v y) (d₃ : ¬ J.Adj a y) (d₄ : ¬ J.Adj a b)
      (d₅ : ¬ J.Adj x b) : False := by
    let f : Fin 5 → Fin n := ![v, a, x, y, b]
    have adj : ∀ i j, (cycleGraph 5).Adj i j ↔ J.Adj (f i) (f j) := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact iff_of_false (by decide) (by simp)
      · exact iff_of_true (by decide) e₁
      · exact iff_of_false (by decide) d₁
      · exact iff_of_false (by decide) d₂
      · exact iff_of_true (by decide) e₅.symm
      · exact iff_of_true (by decide) e₁.symm
      · exact iff_of_false (by decide) (by simp)
      · exact iff_of_true (by decide) e₂
      · exact iff_of_false (by decide) d₃
      · exact iff_of_false (by decide) d₄
      · exact iff_of_false (by decide) (fun h => d₁ h.symm)
      · exact iff_of_true (by decide) e₂.symm
      · exact iff_of_false (by decide) (by simp)
      · exact iff_of_true (by decide) e₃
      · exact iff_of_false (by decide) d₅
      · exact iff_of_false (by decide) (fun h => d₂ h.symm)
      · exact iff_of_false (by decide) (fun h => d₃ h.symm)
      · exact iff_of_true (by decide) e₃.symm
      · exact iff_of_false (by decide) (by simp)
      · exact iff_of_true (by decide) e₄
      · exact iff_of_true (by decide) e₅
      · exact iff_of_false (by decide) (fun h => d₄ h.symm)
      · exact iff_of_false (by decide) (fun h => d₅ h.symm)
      · exact iff_of_true (by decide) e₄.symm
      · exact iff_of_false (by decide) (by simp)
    have twins : ∀ i j : Fin 5,
        (∀ k, (cycleGraph 5).Adj i k ↔ (cycleGraph 5).Adj j k) → i = j := by decide
    have inj : Function.Injective f := by
      intro i j h
      apply twins i j
      intro k
      rw [adj i k, adj j k, h]
    exact hj ⟨⟨f, inj⟩, by ext i j; exact adj i j⟩
  let nbr (J : SimpleGraph (Fin n)) (v : Fin n) (U : Finset (Fin n)) :=
    U.filter (J.Adj v)
  let cov (J : SimpleGraph (Fin n)) (B T : Finset (Fin n)) :=
    B.filter fun x => ∃ a ∈ T, J.Adj a x
  have nmem {K v U x} : x ∈ nbr K v U ↔ x ∈ U ∧ K.Adj v x := Finset.mem_filter
  have cmem {K B T x} : x ∈ cov K B T ↔ x ∈ B ∧ ∃ a ∈ T, K.Adj a x :=
    Finset.mem_filter
  have nsub K v U : nbr K v U ⊆ U := fun _ hx => (nmem.mp hx).1
  have nm J v {S T} (h : S ⊆ T) : nbr J v S ⊆ nbr J v T := by
    intro x hx
    obtain ⟨hx, he⟩ := nmem.mp hx
    exact nmem.mpr ⟨h hx, he⟩
  have nonadj {J : SimpleGraph (Fin n)} {v U x} (hx : x ∈ nbr Jᶜ v U) :
      ¬ J.Adj v x := by
    have he := (nmem.mp hx).2
    change v ≠ x ∧ ¬ J.Adj v x at he
    exact he.2
  have nd J v U : Disjoint (nbr J v U) (nbr Jᶜ v U) :=
    Finset.disjoint_left.mpr fun _ hx hy => nonadj (J := J) hy (nmem.mp hx).2
  have parts J {v U} (hv : v ∈ U) :
      w (nbr J v U) + w (nbr Jᶜ v U) + 1 = w U := by
    have e : nbr J v U ∪ nbr Jᶜ v U = U.erase v := by
      ext x
      simp only [Finset.mem_union, nmem, SimpleGraph.compl_adj, Finset.mem_erase]
      by_cases he : v = x
      · subst x
        simp
      · by_cases ha : J.Adj v x <;> simp [he, Ne.symm he, ha]
    have h := Finset.card_union_of_disjoint (nd J v U)
    rw [e, Finset.card_erase_of_mem hv] at h
    have hp := Finset.card_pos.mpr (show U.Nonempty from ⟨v, hv⟩)
    dsimp [w]
    exact_mod_cast (show (nbr J v U).card + (nbr Jᶜ v U).card + 1 = U.card by omega)
  have missed {J v U S} (hs : S ⊆ nbr J v U) (hi : stable J S) :
      w S + z J (nbr Jᶜ v U \ cov J (nbr Jᶜ v U) S) ≤ z J U := by
    let W := nbr Jᶜ v U \ cov J (nbr Jᶜ v U) S
    have h₁ {a} (ha : a ∈ S) : a ∈ U ∧ J.Adj v a := nmem.mp (hs ha)
    have h₂ {x} (hx : x ∈ pick J W) :
        x ∈ U ∧ ¬ J.Adj v x ∧ ∀ a ∈ S, ¬ J.Adj a x := by
      have hxW : x ∈ nbr Jᶜ v U \ cov J (nbr Jᶜ v U) S := (picked J W).1 hx
      obtain ⟨hxB, hcov⟩ := Finset.mem_sdiff.mp hxW
      exact ⟨(nmem.mp hxB).1, nonadj (J := J) hxB,
        fun a ha he => hcov (cmem.mpr ⟨hxB, a, ha, he⟩)⟩
    have hd : Disjoint S (pick J W) :=
      Finset.disjoint_left.mpr fun _ ha hx => (h₂ hx).2.1 (h₁ ha).2
    calc
      _ = w (S ∪ pick J W) := by
        change (S.card : ℝ) + ((pick J W).card : ℝ) = ((S ∪ pick J W).card : ℝ)
        rw [Finset.card_union_of_disjoint hd, Nat.cast_add]
      _ ≤ z J U := by
        apply cap
        · intro x hx
          exact (Finset.mem_union.mp hx).elim (fun h => (h₁ h).1) (fun h => (h₂ h).1)
        · intro x hx y hy
          rcases Finset.mem_union.mp hx with hx | hx <;>
            rcases Finset.mem_union.mp hy with hy | hy
          · exact hi x hx y hy
          · exact (h₂ hy).2.2 x hx
          · exact fun e => (h₂ hx).2.2 y hy e.symm
          · exact (picked J W).2 x hx y hy
  let reg (J : SimpleGraph (Fin n)) (U : Finset (Fin n)) (k : ℕ) :=
    ∀ X ⊆ U, w X ≤ w U * (z J X / z J U) ^ k
  have cover {J v U S k} (hf : free J) (hu : U.Nonempty) (hr : reg J U k)
      (hs : S ⊆ nbr J v U) (hi : stable J S) (m l : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l)
      (deg : ∀ a ∈ S, w (nbr J a (nbr Jᶜ v U)) ≤ m)
      (scale : ∀ t y : ℝ, 2 ≤ t → 0 ≤ y → y ≤ m → y * t ^ k ≤ w U →
        y * t * (t - 1) ≤ l) :
      w (cov J (nbr Jᶜ v U) S) ≤ m + l := by
    let B := nbr Jᶜ v U
    have aux (T : Finset (Fin n)) (hts : T ⊆ S) (ht : T.Nonempty) :
        w (cov J B T) ≤ m + l * (1 - (w T)⁻¹) := by
      induction T using Finset.strongInductionOn
      · rename_i T ih
        by_cases h₁ : T.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h₁
          have e : cov J B {a} = nbr J a B := by
            ext x
            simp [cmem, nmem]
          rw [e, wsing]
          simpa only [inv_one, sub_self, mul_zero, add_zero] using deg a (hts (by simp))
        have ht₂ : 2 ≤ T.card := by
          have := Finset.card_pos.mpr ht
          omega
        let P (a : Fin n) := cov J B T \ cov J B (T.erase a)
        have priv {a x} (hx : x ∈ P a) :
            x ∈ B ∧ J.Adj a x ∧ ∀ b ∈ T, J.Adj b x → b = a := by
          have hx' : x ∈ cov J B T \ cov J B (T.erase a) := hx
          obtain ⟨htx, hrest⟩ := Finset.mem_sdiff.mp hx'
          obtain ⟨hxB, c, hc, hcx⟩ := cmem.mp htx
          have uniq : ∀ b ∈ T, J.Adj b x → b = a := by
            intro b hb hbx
            by_contra h
            exact hrest (cmem.mpr ⟨hxB, b, Finset.mem_erase.mpr ⟨h, hb⟩, hbx⟩)
          exact ⟨hxB, (uniq c hc hcx) ▸ hcx, uniq⟩
        have sep {a b x y} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
            (hx : x ∈ P a) (hy : y ∈ P b) : ¬ J.Adj x y := by
          obtain ⟨hxB, hax, ux⟩ := priv hx
          obtain ⟨hyB, hby, uy⟩ := priv hy
          exact fun e => hole hf (nmem.mp (hs (hts ha))).2 hax e hby.symm
            (nmem.mp (hs (hts hb))).2.symm
            (nonadj (J := J) hxB) (nonadj (J := J) hyB)
            (fun h => hab (uy a ha h)) (hi a (hts ha) b (hts hb))
            (fun h => hab (ux b hb h.symm).symm)
        have dj : (T : Set (Fin n)).PairwiseDisjoint (fun a => pick J (P a)) := by
          intro a ha b hb hab
          apply Finset.disjoint_left.mpr
          intro x hx hy
          exact hab ((priv ((picked J (P b)).1 hy)).2.2 a ha
            (priv ((picked J (P a)).1 hx)).2.1)
        have total : w (T.biUnion fun a => pick J (P a)) ≤ z J U := by
          apply cap
          · intro x hx
            obtain ⟨a, _, hx⟩ := Finset.mem_biUnion.mp hx
            exact nsub Jᶜ v U (priv ((picked J (P a)).1 hx)).1
          · intro x hx y hy
            obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
            obtain ⟨b, hb, hy⟩ := Finset.mem_biUnion.mp hy
            by_cases e : a = b
            · subst b
              exact (picked J (P a)).2 x hx y hy
            · exact sep ha hb e ((picked J (P a)).1 hx) ((picked J (P b)).1 hy)
        have sumle : (∑ a ∈ T, z J (P a)) ≤ z J U := by
          simpa only [z, w, Finset.card_biUnion dj, Nat.cast_sum] using total
        obtain ⟨a, ha, hmin⟩ := T.exists_min_image (fun a => z J (P a)) ht
        have prodle : w T * z J (P a) ≤ z J U := calc
          _ = ∑ _i ∈ T, z J (P a) := by simp [w, nsmul_eq_mul]
          _ ≤ ∑ i ∈ T, z J (P i) := Finset.sum_le_sum hmin
          _ ≤ _ := sumle
        have ratio : z J (P a) / z J U * w T ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (zp J hu)]
          simpa [mul_comm] using prodle
        have psub : P a ⊆ U := fun _ hx => nsub Jᶜ v U (priv hx).1
        have hpow : w (P a) * w T ^ k ≤ w U := calc
          _ ≤ (w U * (z J (P a) / z J U) ^ k) * w T ^ k :=
            mul_le_mul_of_nonneg_right (hr _ psub) (pow_nonneg (w0 T) _)
          _ = w U * (z J (P a) / z J U * w T) ^ k := by rw [mul_pow]; ring
          _ ≤ w U * 1 ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (div_nonneg (z0 J _) (z0 J U)) (w0 T))
              ratio k) (w0 U)
          _ = _ := by simp
        have pm : w (P a) ≤ m := (wm (show P a ⊆ nbr J a B from
          fun _ hx => nmem.mpr ⟨(priv hx).1, (priv hx).2.1⟩)).trans (deg a (hts ha))
        have bound := scale (w T) (w (P a)) (by dsimp [w]; exact_mod_cast ht₂)
          (w0 _) pm hpow
        have he : w (T.erase a) = w T - 1 := by
          dsimp [w]
          rw [Finset.card_erase_of_mem ha, Nat.cast_sub (by omega), Nat.cast_one]
        have hne : (T.erase a).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
        have recle := ih _ (Finset.erase_ssubset ha) ((Finset.erase_subset _ _).trans hts) hne
        have sub : cov J B (T.erase a) ⊆ cov J B T := by
          intro x hx
          obtain ⟨hx, b, hb, hbx⟩ := cmem.mp hx
          exact cmem.mpr ⟨hx, b, Finset.mem_of_mem_erase hb, hbx⟩
        have add := diff sub
        change w (P a) + w (cov J B (T.erase a)) = w (cov J B T) at add
        have pos := wp hne
        rw [he] at recle pos
        have step : w (P a) ≤ l * ((w T - 1)⁻¹ - (w T)⁻¹) := by
          have divle : w (P a) ≤ l / (w T * (w T - 1)) :=
            (le_div_iff₀ (mul_pos (wp ht) pos)).mpr (by simpa [mul_assoc] using bound)
          convert divle using 1 <;> field_simp [ne_of_gt pos, ne_of_gt (wp ht)] <;> ring
        nlinarith only [step, recle, add]
    by_cases h : S.Nonempty
    · have h' := aux S (fun _ hx => hx) h
      change w (cov J B S) ≤ m + l
      nlinarith only [h', mul_nonneg hl (inv_nonneg.mpr (w0 S))]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simpa [cov, w] using add_nonneg hm hl
  let edges (J : SimpleGraph (Fin n)) (A B : Finset (Fin n)) := ∑ a ∈ A, w (nbr J a B)
  have edgeSum J {A B} (hd : Disjoint A B) :
      edges J A B + edges Jᶜ B A = w A * w B := by
    let entry (K : SimpleGraph (Fin n)) (x y : Fin n) : ℝ := if K.Adj x y then 1 else 0
    have form K X Y : edges K X Y = ∑ x ∈ X, ∑ y ∈ Y, entry K x y := by
      apply Finset.sum_congr rfl
      intro x hx
      change w (nbr K x Y) = ∑ y ∈ Y, if K.Adj x y then (1 : ℝ) else 0
      rw [← Finset.sum_filter]
      simp [w, nbr]
    have rev : edges Jᶜ B A = ∑ x ∈ A, ∑ y ∈ B, entry Jᶜ y x := calc
      _ = ∑ y ∈ B, ∑ x ∈ A, entry Jᶜ y x := form Jᶜ B A
      _ = ∑ x ∈ A, ∑ y ∈ B, entry Jᶜ y x := by rw [Finset.sum_comm]
    rw [form J A B, rev, ← Finset.sum_add_distrib]
    calc
      _ = ∑ x ∈ A, ∑ y ∈ B, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y hy
        have ne : y ≠ x := fun e => Finset.disjoint_left.mp hd hx (e ▸ hy)
        by_cases h : J.Adj x y
        · simp [entry, h, SimpleGraph.compl_adj, h.symm]
        · simp [entry, h, SimpleGraph.compl_adj, ne, show ¬ J.Adj y x from fun e => h e.symm]
      _ = _ := by simp [w, nsmul_eq_mul]
  have dense {J v U} (hf : free J) (hu : U.Nonempty) (hr : reg J U 64)
      (ha : w U / 4096 ≤ w (nbr J v U)) (hb : w U / 4096 ≤ w (nbr Jᶜ v U)) :
      w (nbr J v U) * w (nbr Jᶜ v U) / 2 < edges J (nbr J v U) (nbr Jᶜ v U) := by
    let A := nbr J v U
    let B := nbr Jᶜ v U
    let D := A.filter fun a => w (nbr J a B) ≤ 3 * w B / 4
    change w U / 4096 ≤ w A at ha
    change w U / 4096 ≤ w B at hb
    have dA : D ⊆ A := Finset.filter_subset _ _
    have du : D ⊆ U := dA.trans (nsub J v U)
    have dmem {a} : a ∈ D ↔ a ∈ A ∧ w (nbr J a B) ≤ 3 * w B / 4 := Finset.mem_filter
    have small {X} (hx : X ⊆ U) (hz : z J X ≤ z J U / 2) : w X ≤ w U / 65536 := by
      have rat : z J X / z J U ≤ (1 : ℝ) / 2 := by
        apply (div_le_iff₀ (zp J hu)).mpr
        calc
          z J X ≤ z J U / 2 := hz
          _ = _ := by ring
      calc
        w X ≤ w U * (z J X / z J U) ^ 64 := hr X hx
        _ ≤ w U * ((1 : ℝ) / 2) ^ 64 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (z0 J X) (z0 J U)) rat 64) (w0 U)
        _ ≤ w U * (1 / 65536 : ℝ) := mul_le_mul_of_nonneg_left (by norm_num) (w0 U)
        _ = _ := by ring
    have few : w D < w A / 4 := by
      by_contra! h
      have hz : z J U / 2 < z J D := by
        by_contra! hz
        linarith only [small du hz, h, ha, wp hu]
      let S := pick J D
      have hs : S ⊆ nbr J v U := (picked J D).1.trans dA
      let W := B \ cov J B S
      have left := missed (J := J) (v := v) (U := U) hs (picked J D).2
      change z J D + z J W ≤ z J U at left
      have wu : W ⊆ U := (show W ⊆ B from Finset.sdiff_subset).trans (nsub Jᶜ v U)
      have hw := small wu (by linarith only [left, hz])
      have hc := cover hf hu hr hs (picked J D).2 (3 * w B / 4) (w U / 65536)
        (by linarith only [w0 B]) (by linarith only [w0 U])
        (fun a h => (dmem.mp ((picked J D).1 h)).2) (by
          intro t y ht hy hym hpow
          have hp : (65536 : ℝ) ≤ t ^ 62 := calc
            _ ≤ (2 : ℝ) ^ 62 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht _
          nlinarith only [hpow, mul_le_mul_of_nonneg_right hp (mul_nonneg hy (sq_nonneg t)),
            mul_nonneg hy (show 0 ≤ t by linarith only [ht])])
      have eq := diff (show cov J B S ⊆ B from Finset.filter_subset _ _)
      change w W + w (cov J B S) = w B at eq
      change w (cov J B S) ≤ 3 * w B / 4 + w U / 65536 at hc
      linarith only [eq, hc, hw, hb, wp hu]
    have sumle : w (A \ D) * (3 * w B / 4) ≤ edges J A B := calc
      _ = ∑ _a ∈ A \ D, 3 * w B / 4 := by simp [w, nsmul_eq_mul]
      _ ≤ ∑ a ∈ A \ D, w (nbr J a B) := Finset.sum_le_sum fun a ha' => by
        obtain ⟨ha', hd⟩ := Finset.mem_sdiff.mp ha'
        exact le_of_lt (lt_of_not_ge fun h => hd (dmem.mpr ⟨ha', h⟩))
      _ ≤ ∑ a ∈ A, w (nbr J a B) := Finset.sum_le_sum_of_subset_of_nonneg
        (show A \ D ⊆ A from Finset.sdiff_subset) (fun a _ _ => w0 (nbr J a B))
      _ = _ := rfl
    have eq := diff dA
    have h₁ : 0 < 3 * w (A \ D) - 2 * w A := by linarith only [eq, few, w0 A]
    have h₂ : 0 < w B := by linarith only [hb, wp hu]
    change w A * w B / 2 < edges J A B
    nlinarith only [sumle, mul_pos h₁ h₂]
  have powDown {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (i j : ℕ) (hij : i ≤ j) :
      x ^ j ≤ x ^ i := by
    have h : x ^ (j - i) ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hx hx₁ (j - i)
    calc
      x ^ j = x ^ i * x ^ (j - i) := by rw [← pow_add, show i + (j - i) = j by omega]
      _ ≤ x ^ i * 1 := mul_le_mul_of_nonneg_left h (pow_nonneg hx i)
      _ = _ := mul_one _
  have sparse {J U} (hf : free J) (hu : U.Nonempty) (hr : reg J U 4)
      (hdeg : ∀ a ∈ U, w (nbr J a U) ≤ w U / 1024) : w U ≤ 1 := by
    obtain ⟨v, hv, hvmax⟩ := U.exists_max_image (fun a => w (nbr J a U)) hu
    let A := nbr J v U
    let B := nbr Jᶜ v U
    have hA : w A ≤ w U / 1024 := hdeg v hv
    have hp := parts J hv
    change w A + w B + 1 = w U at hp
    by_cases ha : A.Nonempty
    · let r := z J A / z J U
      have rp : 0 < r := div_pos (zp J ha) (zp J hu)
      have r₁ : r ≤ 1 := (div_le_one (zp J hu)).mpr (zm J (nsub J v U))
      have da : w A ≤ w U * r ^ 4 := hr A (nsub J v U)
      let s := min r (1 / 5 : ℝ)
      have sp : 0 < s := lt_min rp (by norm_num)
      have sr : s ≤ r := min_le_left _ _
      have s₅ : s ≤ 1 / 5 := min_le_right _ _
      have dm : w A ≤ w U * s ^ 4 := by
        rcases le_total r (1 / 5 : ℝ) with h | h
        · simpa only [s, min_eq_left h] using da
        · rw [show s = (1 / 5 : ℝ) from min_eq_right h]
          linarith only [hA, w0 U]
      let S := pick J A
      have dg (a : Fin n) (h : a ∈ S) : w (nbr J a B) ≤ w A :=
        (wm (nm J a (nsub Jᶜ v U))).trans
          (hvmax a (nsub J v U ((picked J A).1 h)))
      have hc := cover (J := J) (v := v) (U := U) (S := S) hf hu hr
        (picked J A).1 (picked J A).2 (w A) (w U * s ^ 2)
        (w0 A) (mul_nonneg (w0 U) (sq_nonneg s)) dg (by
          intro t y ht hy hym hpow
          have p := mul_le_mul hpow (hym.trans dm) hy (w0 U)
          have hstep : y * t * (t - 1) ≤ y * t ^ 2 := by
            nlinarith only [mul_nonneg hy (show 0 ≤ t by linarith only [ht])]
          apply hstep.trans
          by_contra! hlt
          have hsum : 0 < y * t ^ 2 + w U * s ^ 2 := by
            linarith only [hlt, mul_nonneg (w0 U) (sq_nonneg s)]
          nlinarith only [p, mul_pos (sub_pos.mpr hlt) hsum])
      let W := B \ cov J B S
      have hl := missed (J := J) (v := v) (U := U) (S := S) (picked J A).1 (picked J A).2
      change z J A + z J W ≤ z J U at hl
      have wu : W ⊆ U := (show W ⊆ B from Finset.sdiff_subset).trans (nsub Jᶜ v U)
      have ratios : r + z J W / z J U ≤ 1 := by
        change z J A / z J U + z J W / z J U ≤ 1
        rw [← add_div, div_le_one (zp J hu)]
        exact hl
      have wr : z J W / z J U ≤ 1 - s := by linarith only [ratios, sr]
      have down := powDown (div_nonneg (z0 J W) (z0 J U))
        (show z J W / z J U ≤ 1 by linarith only [wr, sp]) 1 4 (by decide)
      rw [pow_one] at down
      have hw := (hr W wu).trans (mul_le_mul_of_nonneg_left (down.trans wr) (w0 U))
      have ha₂ : w A ≤ w U * s ^ 2 :=
        dm.trans (mul_le_mul_of_nonneg_left (powDown sp.le (sr.trans r₁) 2 4 (by decide)) (w0 U))
      have hs₂ : 4 * s ^ 2 < s := by
        have h₄ : 0 < 1 - 4 * s := by linarith only [s₅]
        nlinarith only [mul_pos sp h₄]
      have eq := diff (show cov J B S ⊆ B from Finset.filter_subset _ _)
      change w W + w (cov J B S) = w B at eq
      change w (cov J B S) ≤ w A + w U * s ^ 2 at hc
      nlinarith only [eq, hp, hc, hw, oneW ha, ha₂, mul_lt_mul_of_pos_left hs₂ (wp hu)]
    · have za : w A = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp ha, w]
      have hi : stable J U := by
        intro x hx y hy hxy
        have hmax : w (nbr J x U) ≤ w A := hvmax x hx
        have hpos : 0 < w (nbr J x U) := wp ⟨y, nmem.mpr ⟨hy, hxy⟩⟩
        linarith only [hmax, hpos, za]
      have zu : z J U = w U :=
        le_antisymm (wm (picked J U).1) (cap (J := J) (U := U) (fun _ hx => hx) hi)
      have h := hr {v} (by simpa using hv)
      rw [wsing v, zsing J v, zu, div_pow, one_pow, ← mul_div_assoc, mul_one] at h
      have h₄ := (le_div_iff₀ (pow_pos (wp hu) 4)).mp h
      by_contra! hgt
      have h₂ : 1 ≤ w U ^ 2 := by nlinarith only [hgt, sq_nonneg (w U - 1)]
      nlinarith only [h₄, mul_nonneg (sq_nonneg (w U)) (sub_nonneg.mpr h₂),
        mul_pos (wp hu) (sub_pos.mpr hgt)]
  have optimize (V : Finset (Fin n)) (hv : V.Nonempty) (f : Finset (Fin n) → ℝ)
      (f0 : ∀ X, 0 ≤ f X) (fp : ∀ X : Finset (Fin n), X.Nonempty → 0 < f X) :
      ∃ U ⊆ V, U.Nonempty ∧ ∀ X ⊆ V, w X * f U ≤ w U * f X := by
    let F := V.powerset.filter fun X => X.Nonempty
    have mem {X : Finset (Fin n)} : X ∈ F ↔ X ⊆ V ∧ X.Nonempty := by simp [F]
    have vmem : V ∈ F := mem.mpr ⟨fun _ h => h, hv⟩
    obtain ⟨U, hU, opt⟩ := F.exists_max_image (fun X => w X / f X) ⟨V, vmem⟩
    obtain ⟨huV, hu⟩ := mem.mp hU
    refine ⟨U, huV, hu, ?_⟩
    intro X hx
    by_cases hp : X.Nonempty
    · exact (div_le_div_iff₀ (fp X hp) (fp U hu)).mp (opt X (mem.mpr ⟨hx, hp⟩))
    · have he : w X = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hp, w]
      rw [he, zero_mul]
      exact mul_nonneg (w0 U) (f0 X)
  let V₀ : Finset (Fin n) := Finset.univ
  have wV₀ : w V₀ = (n : ℝ) := by simp [w, V₀]
  have hv₀ : V₀.Nonempty := by
    apply Finset.card_pos.mp
    simpa [V₀] using (show 0 < n by omega)
  let cost (X : Finset (Fin n)) := z G X ^ 64 * z Gᶜ X ^ 64
  have cost0 X : 0 ≤ cost X := mul_nonneg (pow_nonneg (z0 G X) _) (pow_nonneg (z0 Gᶜ X) _)
  have costpos (X : Finset (Fin n)) (hx : X.Nonempty) : 0 < cost X :=
    mul_pos (pow_pos (zp G hx) _) (pow_pos (zp Gᶜ hx) _)
  obtain ⟨U, huV, hu, best⟩ := optimize V₀ hv₀ cost cost0 costpos
  have getReg (J K : SimpleGraph (Fin n))
      (prod : ∀ X, cost X = z J X ^ 64 * z K X ^ 64) : reg J U 64 := by
    intro X hx
    have b := best X (hx.trans huV)
    rw [prod U, prod X] at b
    have b' : w X * z J U ^ 64 * z K U ^ 64 ≤ w U * z J X ^ 64 * z K X ^ 64 := by
      simpa only [mul_assoc] using b
    have hk := pow_le_pow_left₀ (z0 K X) (zm K hx) 64
    have b'' := b'.trans (mul_le_mul_of_nonneg_left hk
      (mul_nonneg (w0 U) (pow_nonneg (z0 J X) 64)))
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (zp J hu) 64)]
    by_contra! h
    exact (not_lt_of_ge b'') (mul_lt_mul_of_pos_right h (pow_pos (zp K hu) 64))
  have hr := getReg G Gᶜ (fun _ => rfl)
  have hrc := getReg Gᶜ G (fun X => mul_comm _ _)
  have unbalanced (v : Fin n) :
      w (nbr G v U) ≤ w U / 4096 ∨ w (nbr Gᶜ v U) ≤ w U / 4096 := by
    by_cases h : w (nbr G v U) ≤ w U / 4096
    · exact Or.inl h
    · right
      by_contra! hb
      have ha : w U / 4096 ≤ w (nbr G v U) := (lt_of_not_ge h).le
      have h₁ := dense (J := G) (v := v) hG hu hr ha hb.le
      have h₂ := dense (J := Gᶜ) (v := v) hGc hu hrc hb.le
        (by simpa only [compl_compl] using ha)
      simp only [compl_compl] at h₂
      nlinarith only [h₁, h₂, edgeSum G (nd G v U)]
  have smallU {J D} (hf : free J) (hreg : reg J U 64) (hd : D ⊆ U)
      (big : w U / 2 ≤ w D) (deg : ∀ a ∈ D, w (nbr J a U) ≤ w U / 4096) : w U ≤ 4 := by
    have hdne : D.Nonempty := by
      by_contra h
      have zeroD : w D = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp h, w]
      linarith only [wp hu, zeroD, big]
    obtain ⟨V, hvD, hv, opt⟩ := optimize D hdne (fun X => z J X ^ 4)
      (fun X => pow_nonneg (z0 J X) _) (fun X hx => pow_pos (zp J hx) _)
    have hvU := hvD.trans hd
    have regV : reg J V 4 := by
      intro X hx
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (zp J hv) 4)]
      exact opt X (hx.trans hvD)
    let r := z J V / z J U
    have rp : 0 < r := div_pos (zp J hv) (zp J hu)
    have r₁ : r ≤ 1 := (div_le_one (zp J hu)).mpr (zm J hvU)
    have gain : w D * r ^ 4 ≤ w V := by
      change w D * (z J V / z J U) ^ 4 ≤ w V
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (zp J hu) 4)]
      exact (opt D (fun _ h => h)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (z0 J D) (zm J hd) 4) (w0 V))
    have lo : (w U / 2) * r ^ 4 ≤ w V :=
      (mul_le_mul_of_nonneg_right big (pow_nonneg rp.le 4)).trans gain
    have up : w V ≤ w U * r ^ 8 :=
      (hreg V hvU).trans (mul_le_mul_of_nonneg_left (powDown rp.le r₁ 8 64 (by decide)) (w0 U))
    have half : (1 : ℝ) / 2 ≤ r ^ 4 := by
      by_contra! h
      nlinarith only [lo, up, mul_pos (mul_pos (wp hu) (pow_pos rp 4)) (sub_pos.mpr h)]
    have ample : w U / 4 ≤ w V := by
      linarith only [lo, mul_le_mul_of_nonneg_left half
        (show 0 ≤ w U / 2 by linarith only [w0 U])]
    have dg (a : Fin n) (ha : a ∈ V) : w (nbr J a V) ≤ w V / 1024 := calc
      _ ≤ w (nbr J a U) := wm (nm J a hvU)
      _ ≤ w U / 4096 := deg a (hvD ha)
      _ ≤ _ := by linarith only [ample]
    linarith only [ample, sparse hf hv regV dg]
  let D := U.filter fun a => w (nbr G a U) ≤ w U / 4096
  have dsub : D ⊆ U := Finset.filter_subset _ _
  have dmem {a} : a ∈ D ↔ a ∈ U ∧ w (nbr G a U) ≤ w U / 4096 := Finset.mem_filter
  have sizeU : w U ≤ 4 := by
    by_cases h : w U / 2 ≤ w D
    · exact smallU (J := G) hG hr dsub h (fun a ha => (dmem.mp ha).2)
    · have big : w U / 2 ≤ w (U \ D) := by
        linarith only [diff dsub, lt_of_not_ge h]
      apply smallU (J := Gᶜ) hGc hrc (show U \ D ⊆ U from Finset.sdiff_subset) big
      intro a ha
      obtain ⟨haU, haD⟩ := Finset.mem_sdiff.mp ha
      exact (unbalanced a).resolve_left (fun h => haD (dmem.mpr ⟨haU, h⟩))
  let M := max (z G V₀) (z Gᶜ V₀)
  have lm : z G V₀ ≤ M := le_max_left _ _
  have rm : z Gᶜ V₀ ≤ M := le_max_right _ _
  have m0 : 0 ≤ M := (z0 G V₀).trans lm
  have cu : 1 ≤ cost U := by
    have p (J : SimpleGraph (Fin n)) : 1 ≤ z J U ^ 64 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) (zone J hu) 64
    change 1 ≤ z G U ^ 64 * z Gᶜ U ^ 64
    simpa only [one_mul] using
      mul_le_mul (p G) (p Gᶜ) (show (0 : ℝ) ≤ 1 by norm_num) (pow_nonneg (z0 G U) 64)
  have cv : cost V₀ ≤ M ^ 128 := calc
    _ ≤ M ^ 64 * M ^ 64 := mul_le_mul
      (pow_le_pow_left₀ (z0 G V₀) lm 64) (pow_le_pow_left₀ (z0 Gᶜ V₀) rm 64)
      (pow_nonneg (z0 Gᶜ V₀) 64) (pow_nonneg m0 64)
    _ = _ := (pow_add M 64 64).symm
  have nb : (n : ℝ) ≤ 4 * M ^ 128 := calc
    _ = w V₀ := wV₀.symm
    _ = w V₀ * 1 := (mul_one _).symm
    _ ≤ w V₀ * cost U := mul_le_mul_of_nonneg_left cu (w0 V₀)
    _ ≤ w U * cost V₀ := best V₀ (fun _ h => h)
    _ ≤ _ := mul_le_mul sizeU cv (cost0 V₀) (by norm_num)
  have large : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have four : 4 < M ^ 128 := by linarith only [large, nb]
  have mn : (n : ℝ) < M ^ (256 : ℕ) := calc
    _ ≤ 4 * M ^ 128 := nb
    _ < M ^ 128 * M ^ 128 := mul_lt_mul_of_pos_right four (by linarith only [four])
    _ = _ := (pow_add M 128 128).symm
  have bound : (n : ℝ) ^ (256 : ℝ)⁻¹ < M := calc
    _ < (M ^ (256 : ℕ)) ^ (256 : ℝ)⁻¹ :=
      Real.rpow_lt_rpow (Nat.cast_nonneg _) mn (by norm_num)
    _ = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul m0] <;> norm_num
  rcases le_total (z G V₀) (z Gᶜ V₀) with h | h
  · have eq : M = z Gᶜ V₀ := max_eq_right h
    rw [eq] at bound
    refine ⟨pick Gᶜ V₀, bound, Or.inl ?_⟩
    intro x hx y hy hxy
    by_contra hna
    exact (picked Gᶜ V₀).2 x hx y hy (show Gᶜ.Adj x y from ⟨hxy, hna⟩)
  · have eq : M = z G V₀ := max_eq_left h
    rw [eq] at bound
    refine ⟨pick G V₀, bound, Or.inr ?_⟩
    intro x hx y hy hxy
    exact ⟨hxy, (picked G V₀).2 x hx y hy⟩

end Erdos61
