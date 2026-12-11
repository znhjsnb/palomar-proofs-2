/-
Copyright 2026 The Formal Conjectures Authors.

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
# Erdős Problem 620

*References:*
- [erdosproblems.com/620](https://www.erdosproblems.com/620)
- [BoHi91] Bollobás, B. and Hind, H. R., *Graphs without large triangle free subgraphs*.
  Discrete Math. (1991), 119-131.
- [ErRo62] Erdős, P. and Rogers, C. A., *The construction of certain graphs*.
  Canadian J. Math. (1962), 702-707.
- [MSV26] Morris, R., Sahasrabudhe, J. and Verstraëte, J., *On the Erdős–Rogers function*.
  arXiv:2607.16118 (2026).
- [MuVe24] Mubayi, D. and Verstraëte, J., *On the order of the classical Erdős–Rogers functions*.
  Bull. London Math. Soc. (2025). arXiv:2401.02548.
- [Sh95] Shearer, J. B., *On the independence number of sparse graphs*.
  Random Structures Algorithms (1995), 269-271.
- [Wo13] Wolfovitz, G., *$K_4$-free graphs without large induced triangle-free subgraphs*.
  Combinatorica (2013), 623-631.
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos620

/-- The maximum number of vertices of an induced triangle-free subgraph of `G` -- that is, the
largest size of a vertex set of `G` spanning no triangle. -/

noncomputable def triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter
    (fun S : Finset V => G.CliqueFreeOn (S : Set V) 3)).sup Finset.card

/-- `f n` is the largest `m` such that every $K_4$-free graph on `n` vertices contains an
induced triangle-free subgraph on `m` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ triangleFreeNumber G = k}

/-- Sanity check: `triangleFreeNumber G` is at most the number of vertices of `G`. -/
theorem triangleFreeNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    triangleFreeNumber G ≤ Fintype.card V := by
  classical
  unfold triangleFreeNumber
  apply Finset.sup_le
  intro S _
  simpa using Finset.card_le_card (Finset.subset_univ S)

/-- Any triangle-free vertex set is a lower bound for `triangleFreeNumber`. -/
theorem card_le_triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hS : G.CliqueFreeOn (S : Set V) 3) : S.card ≤ triangleFreeNumber G := by
  classical
  unfold triangleFreeNumber
  exact Finset.le_sup (f := Finset.card) (by simpa using hS)

/-- Sanity check: `f n ≤ n`, witnessed by the empty graph, which is $K_4$-free. -/
theorem f_le (n : ℕ) : f n ≤ n := by
  calc f n ≤ triangleFreeNumber (⊥ : SimpleGraph (Fin n)) :=
        Nat.sInf_le ⟨⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩
    _ ≤ n := by simpa using triangleFreeNumber_le_card (⊥ : SimpleGraph (Fin n))

/-- Sanity check: `f 3 = 2`. The triangle $K_3$ is $K_4$-free and its only 3-vertex set is a
triangle, while any two vertices span no triangle. Unlike `f_le`, this depends on both clique
sizes in the definitions: with `CliqueFreeOn _ 2` it would be `1`, and with `CliqueFree 3` it
would be `3`. -/
theorem f_three : f 3 = 2 := by
  classical
  apply le_antisymm
  · calc f 3 ≤ triangleFreeNumber (⊤ : SimpleGraph (Fin 3)) :=
          Nat.sInf_le ⟨⊤, SimpleGraph.cliqueFree_of_card_lt (by simp), rfl⟩
      _ ≤ 2 := by
          unfold triangleFreeNumber
          apply Finset.sup_le
          intro S hS
          by_contra! h
          have hcard : S.card = Fintype.card (Fin 3) := by
            have := Finset.card_le_univ S
            simp only [Fintype.card_fin] at this ⊢
            omega
          obtain rfl := Finset.eq_univ_of_card S hcard
          have hK : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ :=
            ⟨SimpleGraph.IsClique.top _, by simp⟩
          exact (Finset.mem_filter.mp hS).2 (Set.Subset.refl _) hK
  · unfold f
    refine le_csInf ⟨_, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩ ?_
    rintro k ⟨G, -, rfl⟩
    have h := card_le_triangleFreeNumber G ({0, 1} : Finset (Fin 3))
      (SimpleGraph.cliqueFreeOn_of_card_lt G (by decide))
    have h2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rwa [h2] at h

/--
$f(n) = n^{1/2 + o(1)}$, which follows from the two bounds above. Formally, and weaker than
them: for every $\varepsilon > 0$, $n^{1/2 - \varepsilon} \le f(n) \le n^{1/2 + \varepsilon}$
for all sufficiently large $n$.
-/
theorem erdos_620.variants.exponent_half :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  classical
  have relAdj {V : Type} (R : V → V → Prop) (u v : V)
      (hs : R v u ↔ R u v) (hn : R u v → u ≠ v) :
      (SimpleGraph.fromRel R).Adj u v ↔ R u v := by
    have hn' : R u v → v ≠ u := fun h => (hn h).symm
    dsimp only [SimpleGraph.fromRel]
    tauto
  have lower (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 - ε) ≤ (f n : ℝ) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      tendsto_atTop.1 hlim ((2 : ℝ) ^ (1 / ε))] with n hn hcut
    have hN : n ≤ f n * (f n + 1) := by
      have hne : {k : ℕ | ∃ G : SimpleGraph (Fin n),
          G.CliqueFree 4 ∧ triangleFreeNumber G = k}.Nonempty :=
        ⟨_, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩
      obtain ⟨G, hG, hk⟩ := Nat.sInf_mem hne
      change triangleFreeNumber G = f n at hk
      rw [← hk]
      let N (v : Fin n) := Finset.univ.filter (G.Adj v)
      have deg (v : Fin n) : (N v).card ≤ triangleFreeNumber G := by
        apply card_le_triangleFreeNumber
        intro t ht hK
        have adj (w) (hw : w ∈ t) : G.Adj v w := (Finset.mem_filter.mp (ht hw)).2
        have hv : v ∉ t := by
          intro h
          simpa using adj v h
        apply @hG (insert v t)
        refine ⟨?_, by rw [Finset.card_insert_of_notMem hv, hK.2]⟩
        intro x hx y hy hxy
        by_cases hxv : x = v
        · subst x
          have hyt : y ∈ t := (Finset.mem_insert.mp hy).resolve_left hxy.symm
          exact adj y hyt
        · have hxt : x ∈ t := (Finset.mem_insert.mp hx).resolve_left hxv
          by_cases hyv : y = v
          · subst y
            exact (adj x hxt).symm
          · have hyt : y ∈ t := (Finset.mem_insert.mp hy).resolve_left hyv
            exact hK.1 hxt hyt hxy
      let P : Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin n)).powerset.filter
          (fun (S : Finset (Fin n)) => G.CliqueFreeOn (S : Set (Fin n)) 3)
      have hempty : G.CliqueFreeOn ((∅ : Finset (Fin n)) : Set (Fin n)) 3 := by
        intro t ht hK
        have hsub : t ⊆ (∅ : Finset (Fin n)) := by
          intro w hw
          exact ht hw
        have hc := Finset.card_le_card hsub
        rw [hK.2, Finset.card_empty] at hc
        exact (by decide : ¬ (3 : ℕ) ≤ 0) hc
      have hP : P.Nonempty :=
        ⟨(∅ : Finset (Fin n)), Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ (∅ : Finset (Fin n))), hempty⟩⟩
      obtain ⟨S, hS, hmax⟩ := P.exists_max_image Finset.card hP
      have hfree : G.CliqueFreeOn (S : Set (Fin n)) 3 := (Finset.mem_filter.mp hS).2
      have cover : Finset.univ ⊆ S.biUnion (fun v => insert v (N v)) := by
        intro v _
        by_contra hv
        have hout : v ∉ S := fun h =>
          hv (Finset.mem_biUnion.mpr ⟨v, h, Finset.mem_insert_self v (N v)⟩)
        have hnon (w : Fin n) (hw : w ∈ S) : ¬ G.Adj w v := by
          intro hwv
          apply hv
          refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert.mpr (Or.inr ?_)⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
        have hnew : G.CliqueFreeOn (↑(insert v S) : Set (Fin n)) 3 := by
          intro t ht hK
          by_cases hvt : v ∈ t
          · have hp : 0 < (t.erase v).card := by
              simp [Finset.card_erase_of_mem hvt, hK.2]
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
            obtain ⟨hne', hwt⟩ := Finset.mem_erase.mp hw
            exact hnon w ((Finset.mem_insert.mp (ht hwt)).resolve_left hne')
              (hK.1 hwt hvt hne')
          · refine hfree ?_ hK
            intro w hw
            exact (Finset.mem_insert.mp (ht hw)).resolve_left (fun e => hvt (e ▸ hw))
        have hin : insert v S ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hnew⟩
        have hm := hmax (insert v S) hin
        rw [Finset.card_insert_of_notMem hout] at hm
        omega
      calc
        n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ _ := Finset.card_le_card cover
        _ ≤ S.sum (fun v => (insert v (N v)).card) := by apply Finset.card_biUnion_le
        _ ≤ S.sum (fun _ => triangleFreeNumber G + 1) := by
          apply Finset.sum_le_sum
          intro v _
          rw [Finset.card_insert_of_notMem (show v ∉ N v by simp [N])]
          exact Nat.succ_le_succ (deg v)
        _ = S.card * (triangleFreeNumber G + 1) := by simp [nsmul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_triangleFreeNumber G S hfree)
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    have hf : 1 ≤ f n := by
      by_contra! h
      have hz : f n = 0 := by omega
      simp [hz] at hN
      omega
    have hf₁ : (1 : ℝ) ≤ f n := by exact_mod_cast hf
    have hNR : (n : ℝ) ≤ (f n : ℝ) * ((f n : ℝ) + 1) := by exact_mod_cast hN
    have hsq : Real.sqrt (n : ℝ) ≤ 2 * (f n : ℝ) := calc
      _ ≤ Real.sqrt ((2 * (f n : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith only [hNR, sq_nonneg (f n : ℝ),
          mul_nonneg (show 0 ≤ (f n : ℝ) by positivity) (sub_nonneg.mpr hf₁)]
      _ = _ := Real.sqrt_sq (by positivity)
    have hp : (2 : ℝ) ≤ (n : ℝ) ^ ε := calc
      2 = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          div_mul_cancel₀ _ hε.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hcut hε.le
    rw [Real.rpow_sub hnR, ← Real.sqrt_eq_rpow]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hnR _)).mpr
    exact hsq.trans (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hp (show 0 ≤ (f n : ℝ) by positivity))
  have colors {L : Type} [Fintype L] (n r : ℕ) (l : Fin n → Fin r → L)
      (hm : 0 < Fintype.card L) (hs : 3 * n * 2 ^ r < 3 ^ r) :
      ∃ c : Fin n → Fin r → Fin 3, ∀ b : L → Fin 3,
        (Finset.univ.filter (fun v => ∀ i, c v i ≠ b (l v i))).card < Fintype.card L := by
    let m := Fintype.card L
    change 0 < m at hm
    let C := Fin n → Fin r → Fin 3
    let P := (Finset.univ : Finset (Fin n)).powersetCard m
    let B (b : L → Fin 3) (t : Finset (Fin n)) : Finset C :=
      Finset.univ.filter (fun c => ∀ v ∈ t, ∀ i, c v i ≠ b (l v i))
    have bit : ∀ a x y : Fin 3, x ≠ a → y ≠ a →
        decide (x = a + 1) = decide (y = a + 1) → x = y := by decide
    have count (b : L → Fin 3) (t : Finset (Fin n)) :
        (B b t).card ≤ (2 ^ r) ^ t.card * (3 ^ r) ^ (n - t.card) := by
      let e : ↥(B b t) → (↥t → Fin r → Bool) × (↥(tᶜ) → Fin r → Fin 3) :=
        fun c => (fun v i => decide (c.val v.val i = b (l v.val i) + 1), fun v => c.val v.val)
      have he : Function.Injective e := by
        intro c d h
        apply Subtype.ext
        funext v i
        by_cases hv : v ∈ t
        · exact bit _ _ _ ((Finset.mem_filter.mp c.property).2 v hv i)
            ((Finset.mem_filter.mp d.property).2 v hv i)
            (congrFun (congrFun (congrArg Prod.fst h) ⟨v, hv⟩) i)
        · exact congrFun (congrFun (congrArg Prod.snd h) ⟨v, Finset.mem_compl.mpr hv⟩) i
      simpa [Fintype.card_fun, Finset.card_compl] using Fintype.card_le_of_injective e he
    by_contra! bad
    have hmn : m ≤ n := by
      obtain ⟨b, hb⟩ := bad (fun _ _ => 0)
      exact hb.trans ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)
    let J := (L → Fin 3) × ↥P
    let bucket (j : J) := B j.1 j.2.val
    have cover : (Finset.univ : Finset C) ⊆ Finset.univ.biUnion bucket := by
      intro c _
      obtain ⟨b, hb⟩ := bad c
      obtain ⟨t, ht, htm⟩ := Finset.exists_subset_card_eq hb
      have htP : t ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htm⟩
      refine Finset.mem_biUnion.mpr ⟨(b, ⟨t, htP⟩), Finset.mem_univ _, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv i =>
        (Finset.mem_filter.mp (ht hv)).2 i⟩
    have hj : Fintype.card J ≤ 3 ^ m * n ^ m := by
      have hp : n.choose m ≤ n ^ m := by apply Nat.choose_le_pow
      simpa [J, P, m, Fintype.card_fun, Finset.card_powersetCard] using
        Nat.mul_le_mul_left (3 ^ m) hp
    let W := (2 ^ r) ^ m * (3 ^ r) ^ (n - m)
    have hc : (3 ^ r) ^ n ≤ (3 ^ m * n ^ m) * W := calc
      (3 ^ r) ^ n = (Finset.univ : Finset C).card := by simp [C]
      _ ≤ _ := Finset.card_le_card cover
      _ ≤ Finset.univ.sum (fun j : J => (bucket j).card) := by apply Finset.card_biUnion_le
      _ ≤ Finset.univ.sum (fun _ : J => W) := by
        apply Finset.sum_le_sum
        intro j _
        have ht := (Finset.mem_powersetCard.mp j.2.property).2
        simpa only [bucket, W, ht] using count j.1 j.2.val
      _ = Fintype.card J * W := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hj
    apply not_lt_of_ge hc
    calc
      _ = (3 * n * 2 ^ r) ^ m * (3 ^ r) ^ (n - m) := by
        simp only [W, mul_pow, mul_assoc]
      _ < (3 ^ r) ^ m * (3 ^ r) ^ (n - m) :=
        Nat.mul_lt_mul_of_pos_right (by apply Nat.pow_lt_pow_left <;> omega) (by positivity)
      _ = _ := by rw [← pow_add, show m + (n - m) = n by omega]
  have graphBound {L : Type} [Fintype L] {n d r : ℕ}
      (l : Fin n → Fin r → L) (idx : L → Fin r) (hidx : ∀ v i, idx (l v i) = i)
      (A B : Fin n → Fin d → ℤ)
      (pos : ∀ {u v : Fin n} {i : Fin r}, l u i = l v i → ∀ z,
        B u z + (i.val : ℤ) * A u z = B v z + (i.val : ℤ) * A v z)
      (rad : ∀ {u v : Fin n} {i : Fin r}, l u i = l v i →
        Finset.univ.sum (fun z => A u z ^ 2) = Finset.univ.sum (fun z => A v z ^ 2))
      (diff : ∀ {u v : Fin n} {i : Fin r}, u ≠ v → l u i = l v i →
        ∃ z, A u z ≠ A v z)
      (hm : 0 < Fintype.card L) (hs : 3 * n * 2 ^ r < 3 ^ r) :
      f n ≤ Fintype.card L := by
    have uniq {u v : Fin n} {i j : Fin r} (hne : u ≠ v)
        (hi : l u i = l v i) (hj : l u j = l v j) : i = j := by
      obtain ⟨z, hz⟩ := diff hne hi
      have hp : ((i.val : ℤ) - j.val) * (A u z - A v z) = 0 := by
        linear_combination pos hi z - pos hj z
      apply Fin.ext
      exact Int.ofNat.inj
        (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hz)))
    have concurrent {u v w : Fin n} {i j k : Fin r} (huv : u ≠ v) (huw : u ≠ w)
        (hi : l u i = l v i) (hj : l u j = l w j) (hk : l v k = l w k) : i = j := by
      by_contra hij
      have hki : k ≠ i := by
        rintro rfl
        exact hij (uniq huw (hi.trans hk) hj)
      let X := (i.val : ℤ) - j.val
      let Y := (k.val : ℤ) - j.val
      have rel (z : Fin d) : Y * A w z = X * A u z + (Y - X) * A v z := by
        dsimp only [X, Y]
        linear_combination pos hj z - pos hi z - pos hk z
      have ident (z : Fin d) : X * (Y - X) * (A u z - A v z) ^ 2 =
          X * Y * A u z ^ 2 + (Y - X) * Y * A v z ^ 2 - Y ^ 2 * A w z ^ 2 := by
        linear_combination (Y * A w z + (X * A u z + (Y - X) * A v z)) * rel z
      have hsum : X * (Y - X) * Finset.univ.sum (fun z => (A u z - A v z) ^ 2) = 0 := by
        rw [Finset.mul_sum]
        simp only [ident, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← rad hi, ← rad hj]
        ring
      obtain ⟨z, hz⟩ := diff huv hi
      have hp : 0 < Finset.univ.sum (fun z => (A u z - A v z) ^ 2) :=
        lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))
          (Finset.single_le_sum (f := fun t => (A u t - A v t) ^ 2)
            (fun t _ => sq_nonneg _) (Finset.mem_univ z))
      have hx : X ≠ 0 := by
        intro h
        apply hij
        apply Fin.ext
        exact Int.ofNat.inj (sub_eq_zero.mp (show (i.val : ℤ) - j.val = 0 from h))
      have hy : Y - X ≠ 0 := by
        intro h
        apply hki
        apply Fin.ext
        have hh : (k.val : ℤ) = i.val := by
          dsimp only [X, Y] at h
          linarith only [h]
        exact Int.ofNat.inj hh
      exact (mul_ne_zero (mul_ne_zero hx hy) hp.ne') hsum
    obtain ⟨c, hc⟩ := colors n r l hm hs
    let R (u v : Fin n) := ∃ i, l u i = l v i ∧ c u i ≠ c v i
    let G := SimpleGraph.fromRel R
    have flip {u v} : R u v → R v u := fun ⟨i, h, h'⟩ => ⟨i, h.symm, h'.symm⟩
    have adj (u v : Fin n) : G.Adj u v ↔ R u v := by
      apply relAdj R u v
      · exact ⟨flip, flip⟩
      · rintro ⟨i, _, h⟩ rfl
        exact h rfl
    have hG : G.CliqueFree 4 := by
      intro S hS
      have hcard : S.card = 4 := hS.2
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      obtain ⟨i, hi, _⟩ := (adj _ _).mp (hS.1 hu hv huv)
      have same {z} (hz : z ∈ S) : l u i = l z i := by
        by_cases huz : u = z
        · exact congrArg (fun y => l y i) huz
        by_cases hvz : v = z
        · exact hi.trans (congrArg (fun y => l y i) hvz)
        obtain ⟨j, hj, _⟩ := (adj _ _).mp (hS.1 hu hz huz)
        obtain ⟨k, hk, _⟩ := (adj _ _).mp (hS.1 hv hz hvz)
        simpa only [concurrent huv huz hi hj hk] using hj
      have inj : Function.Injective (fun z : ↥S => c z.val i) := by
        intro z w he
        by_contra h
        have hne : z.val ≠ w.val := fun e => h (Subtype.ext e)
        obtain ⟨j, hj, hjc⟩ := (adj _ _).mp (hS.1 z.property w.property hne)
        have hij := uniq hne ((same z.property).symm.trans (same w.property)) hj
        exact hjc (by simpa only [← hij] using he)
      have hle : S.card ≤ 3 := by simpa using Fintype.card_le_of_injective _ inj
      omega
    have hmem : triangleFreeNumber G ∈ {k : ℕ | ∃ H : SimpleGraph (Fin n),
        H.CliqueFree 4 ∧ triangleFreeNumber H = k} := ⟨G, hG, rfl⟩
    calc
      f n ≤ triangleFreeNumber G := Nat.sInf_le hmem
      _ ≤ Fintype.card L := by
        unfold triangleFreeNumber
        apply Finset.sup_le
        intro S hS
        have ht : G.CliqueFreeOn (S : Set (Fin n)) 3 := (Finset.mem_filter.mp hS).2
        have miss (t : L) : ∃ k : Fin 3, ∀ v ∈ S, l v (idx t) = t → c v (idx t) ≠ k := by
          by_contra! h
          choose x hx hl hcol using h
          have inj : Function.Injective x := by
            intro j k he
            rw [← hcol j, ← hcol k, he]
          let T := Finset.univ.image x
          have hsub : (T : Set (Fin n)) ⊆ S := by
            intro v hv
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
            exact hx j
          apply ht hsub
          refine ⟨?_, by simp [T, Finset.card_image_of_injective _ inj]⟩
          intro u hu v hv huv
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
          apply (adj _ _).mpr
          refine ⟨idx t, (hl j).trans (hl k).symm, ?_⟩
          rw [hcol j, hcol k]
          exact fun he => huv (congrArg x he)
        choose b' hb' using miss
        refine (Finset.card_le_card ?_).trans (hc b').le
        intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i
        have hh := hb' (l v i)
        rw [hidx v i] at hh
        exact hh v hv rfl
  have build (n d r s : ℕ) (hr : 0 < r) (hs : 0 < s)
      (hsize : n ≤ s ^ d * s ^ d) (hsmall : 3 * n * 2 ^ r < 3 ^ r) :
      f n ≤ r * (((d + 1) * s ^ 2) * (r * s) ^ d) := by
    let V := (Fin d → Fin s) × (Fin d → Fin s)
    have hV : n ≤ Fintype.card V := by simpa [V, Fintype.card_fun] using hsize
    let e : Fin n ↪ V :=
      ⟨fun v => (Fintype.equivFin V).symm ⟨v.val, v.isLt.trans_le hV⟩, by
        intro u v h
        apply Fin.ext
        have hh : (⟨u.val, u.isLt.trans_le hV⟩ : Fin (Fintype.card V)) =
            ⟨v.val, v.isLt.trans_le hV⟩ := (Fintype.equivFin V).symm.injective h
        exact congrArg (fun j : Fin (Fintype.card V) => j.val) hh⟩
    let a (v : Fin n) (z : Fin d) := ((e v).1 z).val
    let b (v : Fin n) (z : Fin d) := ((e v).2 z).val
    have ha (v z) : a v z < s := ((e v).1 z).isLt
    have hb (v z) : b v z < s := ((e v).2 z).isLt
    let L := Fin r × Fin ((d + 1) * s ^ 2) × (Fin d → Fin (r * s))
    let l (v : Fin n) (i : Fin r) : L :=
      (i, ⟨Finset.univ.sum (fun z => a v z ^ 2), by
        calc
          _ ≤ Finset.univ.sum (fun _ : Fin d => s ^ 2) :=
            Finset.sum_le_sum (fun z _ => Nat.pow_le_pow_left (ha v z).le 2)
          _ = d * s ^ 2 := by simp
          _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d) (pow_pos hs 2)⟩,
       fun z => ⟨b v z + i.val * a v z, by
        calc
          _ < s + i.val * s := add_lt_add_of_lt_of_le (hb v z)
            (Nat.mul_le_mul_left _ (ha v z).le)
          _ = (i.val + 1) * s := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ i.isLt⟩)
    let A (v : Fin n) (z : Fin d) : ℤ := a v z
    have pos {u v : Fin n} {i : Fin r} (h : l u i = l v i) (z : Fin d) :
        (b u z : ℤ) + (i.val : ℤ) * A u z = (b v z : ℤ) + (i.val : ℤ) * A v z := by
      have h' : b u z + i.val * a u z = b v z + i.val * a v z :=
        congrArg (fun t : L => (t.2.2 z).val) h
      dsimp only [A]
      exact_mod_cast h'
    have rad {u v : Fin n} {i : Fin r} (h : l u i = l v i) :
        Finset.univ.sum (fun z => A u z ^ 2) = Finset.univ.sum (fun z => A v z ^ 2) := by
      have h' : Finset.univ.sum (fun z => a u z ^ 2) = Finset.univ.sum (fun z => a v z ^ 2) :=
        congrArg (fun t : L => t.2.1.val) h
      dsimp only [A]
      exact_mod_cast h'
    have diff {u v : Fin n} {i : Fin r} (hne : u ≠ v) (h : l u i = l v i) :
        ∃ z, A u z ≠ A v z := by
      by_contra! he
      apply hne
      apply e.injective
      apply Prod.ext
      · funext z
        apply Fin.ext
        change a u z = a v z
        exact Int.ofNat.inj (show (a u z : ℤ) = (a v z : ℤ) from he z)
      · funext z
        apply Fin.ext
        change b u z = b v z
        have hp := pos h z
        rw [he z] at hp
        exact Int.ofNat.inj (add_right_cancel hp)
    have hcard : Fintype.card L = r * (((d + 1) * s ^ 2) * (r * s) ^ d) := by
      simp [L, Fintype.card_fun]
    rw [← hcard]
    refine graphBound l (fun t => t.1) (fun _ _ => rfl) A
      (fun v z => (b v z : ℤ)) ?_ ?_ ?_ ?_ hsmall
    · intro u v i h z
      exact pos h z
    · intro u v i h
      exact rad h
    · intro u v i hne h
      exact diff hne h
    · rw [hcard]
      positivity
  have expo (x y δ : ℝ) (hx : 4 ≤ x) (hxy : x ≤ y) (hprod : 8 ≤ x * δ) :
      y * (x + 2) ^ 2 ≤ 2 * x ^ 2 * (y - 1) * (1 / 2 + δ) := by
    have hx0 : 0 ≤ x := by linarith only [hx]
    have hy0 : 0 ≤ y := hx0.trans hxy
    have hy1 : 0 ≤ y - 1 := by linarith only [hx, hxy]
    have hy2 : 0 ≤ y - 2 := by linarith only [hx, hxy]
    calc
      y * (x + 2) ^ 2 ≤ x ^ 2 * (y - 1) + 8 * x * y := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hy0,
          mul_nonneg (sub_nonneg.mpr hxy) hx0, mul_nonneg hx0 hy0]
      _ ≤ x ^ 2 * (y - 1) + 16 * x * (y - 1) := by
        nlinarith only [mul_nonneg hx0 hy2]
      _ ≤ x ^ 2 * (y - 1) + 2 * x ^ 2 * (y - 1) * δ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hprod) (mul_nonneg hx0 hy1)]
      _ = _ := by ring
  have pow2 (k : ℕ) : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  have sqpow (k : ℕ) : (k + 4) ^ 2 ≤ 2 ^ (k + 4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      calc
        (k + 1 + 4) ^ 2 ≤ (k + 4) ^ 2 * 2 := by
          nlinarith only [Nat.zero_le k, Nat.zero_le (k ^ 2)]
        _ ≤ 2 ^ (k + 4) * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 ^ (k + 1 + 4) := (pow_succ (2 : ℕ) (k + 4)).symm
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (max (4 : ℝ) (8 / ε))
  have hdR : (4 : ℝ) ≤ (d : ℝ) := (le_max_left _ _).trans hd.le
  have hd4 : 4 ≤ d := by exact_mod_cast hdR
  have hεd : 8 ≤ (d : ℝ) * ε :=
    (div_le_iff₀ hε).mp ((le_max_right _ _).trans hd.le)
  let D : ℕ := 2 * d ^ 2
  let p₀ : ℕ := 2 * D + d + 4
  have hdpos : 0 < d := by omega
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  filter_upwards [lower ε hε, eventually_ge_atTop ((2 : ℕ) ^ (D * p₀) + 1)] with n hl hn
  refine ⟨hl, ?_⟩
  have hex : ∃ q : ℕ, n ≤ 2 ^ (D * q) := by
    have hnD : n ≤ D * n := by
      simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ D from hD)
    exact ⟨n, hnD.trans ((Nat.le_succ _).trans (pow2 (D * n)))⟩
  let p : ℕ := Nat.find hex
  have hle : n ≤ 2 ^ (D * p) := Nat.find_spec hex
  have hp : p₀ < p := by
    by_contra! h
    have hmono : (2 : ℕ) ^ (D * p) ≤ 2 ^ (D * p₀) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.mul_le_mul_left D h)
    omega
  have hpbound : 2 * D + d + 4 < p := hp
  have hp4 : 4 ≤ p := by omega
  have hdp : d ≤ p := by omega
  have hpD : 2 * D + 1 ≤ p := by omega
  have hprev : 2 ^ (D * (p - 1)) < n :=
    lt_of_not_ge (Nat.find_min hex (show p - 1 < p by omega))
  let k : ℕ := D * p + 2
  let r : ℕ := 2 * k
  let s : ℕ := 2 ^ (d * p)
  have hr : 0 < r := by
    dsimp only [r, k]
    omega
  have hs : 0 < s := by
    dsimp only [s]
    positivity
  have hsize : n ≤ s ^ d * s ^ d := calc
    n ≤ 2 ^ (D * p) := hle
    _ = s ^ d * s ^ d := by
      simp only [D, s, ← pow_mul, ← pow_add] <;> congr 1 <;> ring
  have hkbound : 3 * n < 2 ^ k := calc
    3 * n ≤ 3 * 2 ^ (D * p) := Nat.mul_le_mul_left 3 hle
    _ < 4 * 2 ^ (D * p) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ k := by
      change 4 * 2 ^ (D * p) = (2 : ℕ) ^ (D * p + 2)
      rw [pow_add (2 : ℕ) (D * p) 2]
      exact mul_comm _ _
  have hsmall : 3 * n * 2 ^ r < 3 ^ r := calc
    3 * n * 2 ^ r < 2 ^ k * 2 ^ r := Nat.mul_lt_mul_of_pos_right hkbound (by positivity)
    _ = 8 ^ k := by
      change (2 : ℕ) ^ k * 2 ^ (2 * k) = 8 ^ k
      rw [pow_mul (2 : ℕ) 2 k, ← mul_pow] <;> norm_num
    _ ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
    _ = 3 ^ r := by
      change (9 : ℕ) ^ k = 3 ^ (2 * k)
      rw [pow_mul (3 : ℕ) 2 k] <;> norm_num
  have hrle : r ≤ 2 ^ p := calc
    r = (2 * D) * p + 4 := by
      dsimp only [r, k]
      ring
    _ ≤ (2 * D) * p + p := by omega
    _ = (2 * D + 1) * p := by ring
    _ ≤ p * p := Nat.mul_le_mul_right p hpD
    _ = p ^ 2 := (pow_two p).symm
    _ ≤ 2 ^ p := by
      simpa only [Nat.sub_add_cancel hp4] using sqpow (p - 4)
  have hdle : d + 1 ≤ 2 ^ p := (Nat.succ_le_succ hdp).trans (pow2 p)
  have htop : f n ≤ 2 ^ (p * (d + 2) ^ 2) := calc
    f n ≤ r * (((d + 1) * s ^ 2) * (r * s) ^ d) := build n d r s hr hs hsize hsmall
    _ ≤ 2 ^ p * ((2 ^ p * s ^ 2) * (2 ^ p * s) ^ d) :=
      Nat.mul_le_mul hrle (Nat.mul_le_mul (Nat.mul_le_mul_right _ hdle)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right s hrle) d))
    _ = 2 ^ (p * ((d + 1) * (d + 2))) := by
      simp only [s, ← pow_mul, ← pow_add] <;> congr 1 <;> ring
    _ ≤ 2 ^ (p * (d + 2) ^ 2) := by
      apply pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2)
      apply Nat.mul_le_mul_left p
      rw [pow_two]
      exact Nat.mul_le_mul_right (d + 2) (Nat.le_succ (d + 1))
  have hp1 : 1 ≤ p := by omega
  have hexp : ((p * (d + 2) ^ 2 : ℕ) : ℝ) ≤
      ((D * (p - 1) : ℕ) : ℝ) * (1 / 2 + ε) := by
    have hdpR : (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdp
    simpa only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hp1,
      Nat.cast_one, Nat.cast_ofNat] using expo (d : ℝ) (p : ℝ) ε hdR hdpR hεd
  have hbase : (2 : ℝ) ^ (D * (p - 1) : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast hprev.le
  calc
    (f n : ℝ) ≤ (2 : ℝ) ^ (p * (d + 2) ^ 2 : ℕ) := by exact_mod_cast htop
    _ = (2 : ℝ) ^ ((p * (d + 2) ^ 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (((D * (p - 1) : ℕ) : ℝ) * (1 / 2 + ε)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (D * (p - 1) : ℕ)) ^ (1 / 2 + ε) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ (1 / 2 + ε) := Real.rpow_le_rpow (by positivity) hbase (by positivity)

/-- Any constant multiple of a logarithm is eventually
bounded by any positive power of its argument. -/
theorem eventually_mul_log_le_rpow
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop)
    (C r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, C * Real.log (g n) ≤ (g n) ^ r := by

  -- make constant positive
  let D := max C 1
  have hD : 0 < D := by
    dsimp [D]
    exact lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCD : C ≤ D := le_max_left C 1

  have ho :
      (fun n : ℕ => Real.log (g n)) =o[atTop]
        (fun n : ℕ => (g n) ^ r) :=
    (isLittleO_log_rpow_atTop hr).comp_tendsto hg

  have hb := ho.bound (one_div_pos.mpr hD)

  filter_upwards [hb, tendsto_atTop.1 hg 1] with n hn hn1

  have hg0 : 0 ≤ g n := by linarith
  have hl : 0 ≤ Real.log (g n) :=
    Real.log_nonneg hn1

  change ‖Real.log (g n)‖ ≤
    (1 / D) * ‖(g n) ^ r‖ at hn

  rw [Real.norm_eq_abs, abs_of_nonneg hl,
    Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hg0 r)] at hn

  have hn' : Real.log (g n) ≤ (g n) ^ r / D := by
    simpa [div_eq_mul_inv, mul_comm] using hn

  calc
    C * Real.log (g n) ≤ D * Real.log (g n) :=
      mul_le_mul_of_nonneg_right hCD hl
    _ ≤ (g n) ^ r := by
      simpa [mul_comm] using (le_div_iff₀ hD).mp hn'

end Erdos620
