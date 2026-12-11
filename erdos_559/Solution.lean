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
# Erdős Problem 559

*References:*
- [erdosproblems.com/559](https://www.erdosproblems.com/559)
- [Be83b] Beck, József, _On size Ramsey number of paths, trees, and circuits. I_. J. Graph
  Theory (1983), 115-129.
- [FrPi87] Friedman, J. and Pippenger, N., _Expanding graphs contain all small trees_.
  Combinatorica (1987), 71-76.
- [HKL95] Haxell, P. E. and Kohayakawa, Y. and Łuczak, T., _The induced size-Ramsey number of
  cycles_. Combin. Probab. Comput. (1995), 217-239.
- [RoSz00] Rödl, Vojtěch and Szemerédi, Endre, _On size Ramsey numbers of graphs with bounded
  degree_. Combinatorica (2000), 257-262.
- [Ti22b] Tikhomirov, K., _On bounded degree graphs with large size-Ramsey numbers_.
  arXiv:2210.05818 (2022).
- [DrPe22] N. Draganić and K. Petrova, _Size-Ramsey numbers of graphs with maximum degree three_.
  arXiv:2207.05048 (2022).
-/

@[expose] public section


namespace SimpleGraph

/-- The size Ramsey number `r̂(G, H)` is the minimum number of edges in a graph `F`
such that any 2-coloring of `F`'s edges contains a copy of `G` in one color or `H` in the other. -/
noncomputable def sizeRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { m | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    F.edgeSet.ncard = m ∧
    ∀ (R : SimpleGraph (Fin n)), R ≤ F →
      G.IsContained R ∨ H.IsContained (F \ R) }

end SimpleGraph

open Filter Real SimpleGraph

namespace Erdos559

open scoped Classical in
/-- Friedman and Pippenger [FrPi87] proved the linear bound when $G$ is a tree. -/
theorem erdos_559.variants.trees (d : ℕ) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.IsTree → G.maxDegree ≤ d → (sizeRamsey G G : ℝ) ≤ C * Fintype.card V := by
  classical
  let b := 4 * (d + 2) + 1
  let c := (d + 2) * (b + 2) + b + 1
  let q := c * c
  refine ⟨((q * (2 * c + 1) : ℕ) : ℝ), ?_⟩
  intro V inst G hT hd
  have conn : G.Connected := by
    obtain ⟨h₁, h₂⟩ := hT
    assumption
  letI : Nonempty V := conn.nonempty
  let n := Fintype.card V
  let N := c * n
  let W := Fin N
  let m := 2 * N + 1
  let L := q * m
  have hn : 0 < n := Fintype.card_pos
  have largest {α : Type} [Fintype α] (P : Finset α → Prop) {s : Finset α} (hs : P s) :
      ∃ t, P t ∧ ∀ u, P u → u.card ≤ t.card := by
    let a := Finset.univ.filter P
    have h : s ∈ a := by simp [a, hs]
    obtain ⟨t, ht, hm⟩ := a.exists_max_image Finset.card ⟨s, h⟩
    exact ⟨t, (Finset.mem_filter.mp ht).2, fun u hu => hm u (by simp [a, hu])⟩
  have gap {α : Type} [DecidableEq α] (s t : Finset α) :
      s.card ≤ (s \ t).card + t.card := by
    apply (Finset.card_le_card (show s ⊆ (s \ t) ∪ t from ?_)).trans (Finset.card_union_le _ _)
    intro x hx
    by_cases h : x ∈ t <;> simp [hx, h]
  have sparse : ∃ e : Fin L → W × W, ∀ S T : Finset W, n ≤ S.card → n ≤ T.card →
      ∃ i, (e i).1 ∈ S ∧ (e i).2 ∈ T := by
    let cuts := (Finset.univ : Finset (Finset W × Finset W)).filter
      fun p => n ≤ p.1.card ∧ n ≤ p.2.card
    let allow (p : Finset W × Finset W) := (p.1.product p.2)ᶜ
    let miss (p : Finset W × Finset W) :=
      (Finset.univ : Finset (Fin L → ↥(allow p))).image fun f i => (f i).val
    let bad := cuts.biUnion miss
    let a := (q - 1) * (n * n)
    have hc : 2 ≤ c := by dsimp only [c, b]; omega
    have hq : 1 < q := calc
      1 < 2 * 2 := by decide
      _ ≤ q := Nat.mul_le_mul hc hc
    have hq' : q - 1 + 1 = q := by omega
    have hN : N * N = q * (n * n) := by dsimp only [N, q]; ring
    have ha : 0 < a := Nat.mul_pos (by omega) (Nat.mul_pos hn hn)
    have fill : a + n * n = N * N := calc
      _ = (q - 1 + 1) * (n * n) := by dsimp only [a]; ring
      _ = _ := by rw [hq', hN]
    have count (p : Finset W × Finset W) (hp : p ∈ cuts) : (miss p).card ≤ a ^ L := by
      obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hp).2
      have h := Nat.mul_le_mul hs ht
      have hcard : (allow p).card = N * N - p.1.card * p.2.card := by
        simp [allow, Finset.card_compl, W, Fintype.card_prod]
      calc
        _ ≤ (Finset.univ : Finset (Fin L → ↥(allow p))).card := Finset.card_image_le
        _ = (allow p).card ^ L := by
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    have bern (u k : ℕ) : u ^ (k + 1) + (k + 1) * u ^ k ≤ (u + 1) ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          u ^ ((k + 1) + 1) + ((k + 1) + 1) * u ^ (k + 1) ≤
              (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) := by
            simp only [pow_succ u (k + 1), pow_succ u k]
            ring_nf <;> omega
          _ ≤ (u + 1) ^ ((k + 1) + 1) := by
            simpa only [pow_succ (u + 1) (k + 1)] using Nat.mul_le_mul_right (u + 1) ih
    have doublepow (u : ℕ) : 2 * u ^ (u + 1) ≤ (u + 1) ^ (u + 1) := calc
      _ ≤ u ^ (u + 1) + (u + 1) * u ^ u := by
        simp only [pow_succ u u]
        ring_nf <;> omega
      _ ≤ _ := bern u u
    have half : 2 * a ^ q ≤ (N * N) ^ q := calc
      _ = (2 * (q - 1) ^ q) * (n * n) ^ q := by simp only [a, mul_pow, mul_assoc]
      _ ≤ q ^ q * (n * n) ^ q :=
        Nat.mul_le_mul_right _ (by simpa only [hq'] using doublepow (q - 1))
      _ = _ := by rw [← mul_pow, ← hN]
    have hcuts : cuts.card ≤ 2 ^ (2 * N) := calc
      _ ≤ Fintype.card (Finset W × Finset W) := Finset.card_le_univ _
      _ = _ := by simp [W, Fintype.card_prod, two_mul, pow_add]
    have hlt : (2 : ℕ) ^ (2 * N) < 2 ^ m := by
      have h : 0 < (2 : ℕ) ^ (2 * N) := by positivity
      dsimp only [m]
      rw [pow_succ]
      omega
    have hbad : bad.card < (Finset.univ : Finset (Fin L → W × W)).card := calc
      _ ≤ ∑ p ∈ cuts, (miss p).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ cuts, a ^ L := Finset.sum_le_sum count
      _ = cuts.card * a ^ L := by simp
      _ ≤ 2 ^ (2 * N) * a ^ L := Nat.mul_le_mul_right _ hcuts
      _ < 2 ^ m * a ^ L := Nat.mul_lt_mul_of_pos_right hlt (pow_pos ha _)
      _ = (2 * a ^ q) ^ m := by simp only [L, mul_pow, pow_mul]
      _ ≤ ((N * N) ^ q) ^ m := Nat.pow_le_pow_left half _
      _ = _ := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, W,
          Fintype.card_fin, L, pow_mul]
    obtain ⟨e, he⟩ : ∃ e : Fin L → W × W, e ∉ bad := by
      by_contra! h
      exact (not_le_of_gt hbad) (Finset.card_le_card (fun e _ => h e))
    refine ⟨e, ?_⟩
    intro S T hS hT'
    by_contra h
    have avoid (i : Fin L) : e i ∈ allow (S, T) := by
      change e i ∈ (S.product T)ᶜ
      apply Finset.mem_compl.mpr
      intro hi
      have hp : (e i).1 ∈ S ∧ (e i).2 ∈ T := Finset.mem_product.mp hi
      exact h ⟨i, hp⟩
    apply he
    exact Finset.mem_biUnion.mpr ⟨(S, T), by simp [cuts, hS, hT'],
      Finset.mem_image.mpr ⟨fun i => ⟨e i, avoid i⟩, Finset.mem_univ _, rfl⟩⟩
  let nbr (H : SimpleGraph W) (U A : Finset W) :=
    U.filter fun y => ∃ x ∈ A, H.Adj x y
  have nm (H : SimpleGraph W) (U : Finset W) {A B : Finset W} (h : A ⊆ B) :
      nbr H U A ⊆ nbr H U B := by
    intro y hy
    obtain ⟨hy, x, hx, hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, x, h hx, hxy⟩
  have nu (H : SimpleGraph W) (U A B : Finset W) :
      nbr H U (A ∪ B) = nbr H U A ∪ nbr H U B := by
    ext y
    simp [nbr, or_and_right, exists_or, and_or_left]
  have nr (H : SimpleGraph W) (U E A : Finset W) :
      nbr H (U \ E) A = nbr H U A \ E := by
    ext y
    simp [nbr, and_assoc, and_left_comm, and_comm]
  let Exp (H : SimpleGraph W) (U : Finset W) :=
    ∀ A ⊆ U, A.card ≤ 2 * n → (d + 1) * A.card ≤ (nbr H U A).card
  let Good (H : SimpleGraph W) (U E : Finset W) (l : W → ℕ) :=
    ∀ A ⊆ U, A.card ≤ 2 * n →
      d * A.card ≤ (nbr H (U \ E) A).card + ∑ z ∈ A, l z
  have extend (H : SimpleGraph W) (U E : Finset W) (hex : Exp H U) (hE : E.card < n)
      (w : W) (hw : w ∈ U) (l : W → ℕ) (hl : l w < d) (hg : Good H U E l) :
      ∃ y ∈ U \ E, H.Adj w y ∧
        Good H U (insert y E) (fun z => l z + if z = w then 1 else 0) := by
    let B := nbr H (U \ E)
    let score (A : Finset W) := (B A).card + ∑ z ∈ A, l z
    let tight (A : Finset W) := A ⊆ U ∧ A.card ≤ 2 * n ∧ w ∉ A ∧ score A = d * A.card
    have small {A} (h : tight A) : A.card < n := by
      have h₁ := hex A h.1 h.2.1
      have h₂ : (nbr H U A).card ≤ (B A).card + E.card := by
        simpa only [B, nr] using gap (nbr H U A) E
      have h₃ := h.2.2.2
      dsimp only [score] at h₃
      rw [add_mul, one_mul] at h₁
      omega
    have h₀ : tight ∅ := by simp [tight, score, B, nbr]
    obtain ⟨T, ht, hmax⟩ := largest tight h₀
    have maximal {A} (ha : tight A) : A ⊆ T := by
      have hu := Finset.union_subset ht.1 ha.1
      have hc : (T ∪ A).card ≤ 2 * n := by
        have := Finset.card_union_le T A
        have := small ht
        have := small ha
        omega
      have hi : T ∩ A ⊆ T := Finset.inter_subset_left
      have gi := hg (T ∩ A) (hi.trans ht.1) ((Finset.card_le_card hi).trans ht.2.1)
      have gu := hg (T ∪ A) hu hc
      change d * (T ∩ A).card ≤ score (T ∩ A) at gi
      change d * (T ∪ A).card ≤ score (T ∪ A) at gu
      have hbi : B (T ∩ A) ⊆ B T ∩ B A := fun _ hz =>
        Finset.mem_inter.mpr ⟨nm H _ hi hz, nm H _ Finset.inter_subset_right hz⟩
      have hsub : (B (T ∪ A)).card + (B (T ∩ A)).card ≤ (B T).card + (B A).card := calc
        _ ≤ (B T ∪ B A).card + (B T ∩ B A).card := by
          rw [show B (T ∪ A) = B T ∪ B A from nu H _ T A]
          exact Nat.add_le_add_left (Finset.card_le_card hbi) _
        _ = _ := Finset.card_union_add_card_inter _ _
      have hsum : (∑ z ∈ T ∪ A, l z) + (∑ z ∈ T ∩ A, l z) =
          (∑ z ∈ T, l z) + ∑ z ∈ A, l z := by apply Finset.sum_union_inter
      have hcard := congrArg (d * ·) (Finset.card_union_add_card_inter T A)
      simp only [mul_add] at hcard
      have eqn : score (T ∪ A) = d * (T ∪ A).card := by
        have t₁ := ht.2.2.2
        have t₂ := ha.2.2.2
        dsimp only [score] at t₁ t₂ gi gu ⊢
        omega
      have bound := hmax (T ∪ A) ⟨hu, hc, by simp [ht.2.2.1, ha.2.2.1], eqn⟩
      have eqT : T = T ∪ A := Finset.eq_of_subset_of_card_le Finset.subset_union_left bound
      rw [eqT]
      exact Finset.subset_union_right
    have hwT := ht.2.2.1
    have hi : (insert w T).card ≤ 2 * n := by
      rw [Finset.card_insert_of_notMem hwT]
      have := small ht
      omega
    have more := hg (insert w T) (Finset.insert_subset hw ht.1) hi
    change d * (insert w T).card ≤ (B (insert w T)).card + ∑ z ∈ insert w T, l z at more
    rw [Finset.card_insert_of_notMem hwT, Finset.sum_insert hwT, mul_add, mul_one] at more
    obtain ⟨y, hy, hyt⟩ : ∃ y ∈ B (insert w T), y ∉ B T := by
      by_contra! h
      have hle := Finset.card_le_card h
      have heq := ht.2.2.2
      dsimp only [score] at heq
      omega
    obtain ⟨hyU, v, hv, hvy⟩ := Finset.mem_filter.mp hy
    have hwy : H.Adj w y := by
      rcases Finset.mem_insert.mp hv with hv | hv
      · simpa only [hv] using hvy
      · exact (hyt (Finset.mem_filter.mpr ⟨hyU, v, hv, hvy⟩)).elim
    refine ⟨y, hyU, hwy, ?_⟩
    intro A hA hs
    have old := hg A hA hs
    change d * A.card ≤ (B A).card + ∑ z ∈ A, l z at old
    have remN : nbr H (U \ insert y E) A = (B A).erase y := by
      ext z
      simp [B, nbr, not_or, and_comm, and_left_comm, and_assoc]
    rw [remN, Finset.sum_add_distrib]
    have drop : (B A).card ≤ ((B A).erase y).card + 1 := by
      by_cases hyA : y ∈ B A
      · rw [Finset.card_erase_of_mem hyA]; omega
      · simp [Finset.erase_eq_of_notMem hyA]
    by_cases hwA : w ∈ A
    · have inc : (∑ z ∈ A, if z = w then (1 : ℕ) else 0) = 1 := calc
        _ = (if w = w then (1 : ℕ) else 0) := by
          apply Finset.sum_eq_single w
          · intro z _ hzw
            exact if_neg hzw
          · intro hw'
            exact (hw' hwA).elim
        _ = 1 := if_pos rfl
      rw [inc]
      omega
    · have inc : (∑ z ∈ A, if z = w then (1 : ℕ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro z hz
        exact if_neg (fun h : z = w => hwA (h ▸ hz))
      rw [inc, Nat.add_zero]
      by_cases heq : score A = d * A.card
      · have hyA : y ∉ B A := fun h => hyt (nm H _ (maximal ⟨hA, hs, hwA, heq⟩) h)
        simpa only [Finset.erase_eq_of_notMem hyA] using old
      · dsimp only [score] at heq
        omega
  have embed (H : SimpleGraph W) (U : Finset W) (hU : U.Nonempty) (hex : Exp H U) :
      G.IsContained H := by
    let P (S : Finset V) := ∃ (f : V → W) (l : W → ℕ) (E : Finset (Sym2 V)),
      (S.image f).card = S.card ∧ S.image f ⊆ U ∧
      (∀ z, z ∉ S.image f → l z = 0) ∧
      (∀ a ∈ S, (G.neighborFinset a \ S).card + l (f a) ≤ d) ∧
      Good H U (S.image f) l ∧ E ⊆ G.edgeFinset ∧ E.card + 1 = S.card ∧
      ∀ a b, s(a, b) ∈ E → a ∈ S ∧ b ∈ S ∧ H.Adj (f a) (f b)
    have deg (a : V) (S : Finset V) : (G.neighborFinset a \ S).card ≤ d := by
      apply (Finset.card_le_card (show G.neighborFinset a \ S ⊆ G.neighborFinset a
        from Finset.sdiff_subset)).trans
      simpa using (G.degree_le_maxDegree a).trans hd
    obtain ⟨y₀, hy₀⟩ := hU
    let root := Classical.choice (inferInstance : Nonempty V)
    have start : P {root} := by
      refine ⟨fun _ => y₀, fun _ => 0, ∅, by simp, by simp [hy₀], by simp, ?_, ?_,
        by simp, by simp, by simp⟩
      · intro a ha
        simpa using deg a {root}
      · intro A hA hs
        simp only [Finset.image_singleton, Finset.sum_const_zero, Nat.add_zero]
        have h := hex A hA hs
        rw [add_mul, one_mul] at h
        have h' : (nbr H U A).card ≤ (nbr H (U \ {y₀}) A).card + 1 := by
          simpa only [nr, Finset.card_singleton] using gap (nbr H U A) {y₀}
        by_cases hz : A.card = 0
        · simp [hz]
        · omega
    obtain ⟨S, ⟨f, l, E, hi, him, hout, hcap, hg, hEG, hEc, hem⟩, hmax⟩ := largest P start
    have hinjS : Set.InjOn f (S : Set V) := Finset.card_image_iff.mp hi
    have hfull : S = Finset.univ := by
      by_contra hne
      have hs : S.card < n := by
        by_contra! h
        exact hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [n] using h))
      obtain ⟨x, hx, w, hw, hxw⟩ : ∃ x ∈ S, ∃ w ∉ S, G.Adj x w := by
        by_contra! h
        have closed {a b} (p : G.Walk a b) : a ∈ S → b ∈ S := by
          induction p with
          | nil => exact id
          | cons hab p ih =>
            intro ha
            apply ih
            by_contra hb
            exact h _ ha _ hb hab
        obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
        apply hne
        apply Finset.eq_univ_of_forall
        intro v
        obtain ⟨p⟩ := conn.preconnected a v
        exact closed p ha
      have hwm : w ∈ G.neighborFinset x \ S := by simp [hxw, hw]
      have hpos : 0 < (G.neighborFinset x \ S).card := Finset.card_pos.mpr ⟨w, hwm⟩
      have hfx := Finset.mem_image_of_mem f hx
      have himsmall : (S.image f).card < n := by simpa only [hi] using hs
      have hlx : l (f x) < d := by
        have h := hcap x hx
        omega
      obtain ⟨y, hy, hxy, hgood⟩ :=
        extend H U (S.image f) hex himsmall (f x) (him hfx) l hlx hg
      obtain ⟨hyU, hyout⟩ := Finset.mem_sdiff.mp hy
      let g (a : V) := if a = w then y else f a
      let l' (z : W) := l z + if z = f x then 1 else 0
      have hgw : g w = y := if_pos rfl
      have hge {a : V} (ha : a ∈ S) : g a = f a := if_neg (fun h : a = w => hw (h ▸ ha))
      have himg : (insert w S).image g = insert y (S.image f) := by
        have h : S.image g = S.image f := Finset.image_congr fun _ ha => hge ha
        rw [Finset.image_insert, hgw, h]
      have hyfx : y ≠ f x := by rintro rfl; exact hyout hfx
      have hnotE : s(x, w) ∉ E := fun h => hw (hem x w h).2.1
      have nextP : P (insert w S) := by
        refine ⟨g, l', insert s(x, w) E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [himg, Finset.card_insert_of_notMem hyout, Finset.card_insert_of_notMem hw, hi]
        · rw [himg]
          exact Finset.insert_subset hyU him
        · rw [himg]
          intro z hz
          have ho : z ∉ S.image f := fun h => hz (Finset.mem_insert_of_mem h)
          have hz' : z ≠ f x := by rintro rfl; exact ho hfx
          simp [l', hout z ho, hz']
        · intro a ha
          rcases Finset.mem_insert.mp ha with haw | ha
          · subst a
            simpa [l', hgw, hout y hyout, hyfx] using deg w (insert w S)
          · rw [hge ha]
            by_cases hax : a = x
            · subst a
              have sd : G.neighborFinset x \ insert w S = (G.neighborFinset x \ S).erase w := by
                ext z
                simp [not_or, and_assoc, and_left_comm, and_comm]
              have old := hcap x hx
              have hu : (G.neighborFinset x \ S).card - 1 + (l (f x) + 1) ≤ d := by omega
              simpa only [sd, Finset.card_erase_of_mem hwm, l', if_pos rfl, if_pos True.intro] using hu
            · have hh : f a ≠ f x := fun h => hax (hinjS ha hx h)
              have sub : G.neighborFinset a \ insert w S ⊆ G.neighborFinset a \ S := by
                intro z hz
                obtain ⟨hz, hz'⟩ := Finset.mem_sdiff.mp hz
                exact Finset.mem_sdiff.mpr ⟨hz, fun h => hz' (Finset.mem_insert_of_mem h)⟩
              simpa only [l', if_neg hh, Nat.add_zero] using
                (Nat.add_le_add_right (Finset.card_le_card sub) (l (f a))).trans (hcap a ha)
        · rw [himg]
          exact hgood
        · exact Finset.insert_subset (by simpa using hxw) hEG
        · rw [Finset.card_insert_of_notMem hnotE, Finset.card_insert_of_notMem hw, hEc]
        · intro a b' hab
          rcases Finset.mem_insert.mp hab with hab | hab
          · have hpair : (a = x ∧ b' = w) ∨ (a = w ∧ b' = x) := by
              simpa [Sym2.eq_iff, eq_comm, and_comm, or_comm] using hab
            rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · subst a
              subst b'
              refine ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_self _ _, ?_⟩
              simpa only [hge hx, hgw] using hxy
            · subst a
              subst b'
              refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hx, ?_⟩
              simpa only [hgw, hge hx] using hxy.symm
          · obtain ⟨ha, hb, hadj⟩ := hem a b' hab
            refine ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, ?_⟩
            simpa only [hge ha, hge hb] using hadj
      have hbound := hmax (insert w S) nextP
      rw [Finset.card_insert_of_notMem hw] at hbound
      omega
    subst S
    have hE : E = G.edgeFinset := by
      apply Finset.eq_of_subset_of_card_le hEG
      have hc := hT.card_edgeFinset
      simp only [Finset.card_univ] at hEc
      omega
    have inj : Function.Injective f := by
      intro a b' hab
      exact hinjS (Finset.mem_univ a) (Finset.mem_univ b') hab
    have hom : ∀ ⦃a b' : V⦄, G.Adj a b' → H.Adj (f a) (f b') := by
      intro a b' hab
      have he : s(a, b') ∈ E := by
        rw [hE]
        simpa using hab
      exact (hem a b' he).2.2
    let fh : G →g H := ⟨f, fun {a b'} hab => @hom a b' hab⟩
    refine ⟨⟨fh, ?_⟩⟩
    change Function.Injective f
    exact inj
  have prune (H : SimpleGraph W) (X : Finset W) (k : ℕ)
      (hsize : (d + 2) * k < X.card) :
      G.IsContained H ∨ ∃ A Z : Finset W,
        A ⊆ X ∧ k ≤ A.card ∧ A.card ≤ k + 2 * n ∧ Z.card ≤ (d + 2) * A.card ∧
        A ⊆ Z ∧ ∀ a ∈ A, ∀ y ∈ X \ Z, ¬ H.Adj a y := by
    by_cases hcopy : G.IsContained H
    · exact Or.inl hcopy
    right
    let P (A : Finset W) := A ⊆ X ∧ A.card ≤ k + 2 * n ∧
      ∃ Z : Finset W, Z.card ≤ (d + 2) * A.card ∧ A ⊆ Z ∧
        ∀ a ∈ A, ∀ y ∈ X \ Z, ¬ H.Adj a y
    have h₀ : P ∅ := ⟨by simp, by simp, ∅, by simp, by simp, by simp⟩
    obtain ⟨A, ⟨hAX, hAk, Z, hZ, hAZ, hno⟩, hmax⟩ := largest P h₀
    refine ⟨A, Z, hAX, ?_, hAk, hZ, hAZ, hno⟩
    by_contra! hsmall
    let U := X \ Z
    have hpos : U.Nonempty := by
      apply Finset.card_pos.mp
      have hgap := gap X Z
      have hbound : (d + 2) * A.card ≤ (d + 2) * k := Nat.mul_le_mul_left _ (by omega)
      change 0 < (X \ Z).card
      omega
    have hfail : ¬ Exp H U := fun hh => hcopy (embed H U hpos hh)
    change ¬ (∀ B ⊆ U, B.card ≤ 2 * n → (d + 1) * B.card ≤ (nbr H U B).card) at hfail
    push_neg at hfail
    obtain ⟨B, hBU, hBn, hbad⟩ := hfail
    have hBne : B.card ≠ 0 := by
      intro hz
      simp [hz] at hbad
    have hdis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z ha hb
      exact (Finset.mem_sdiff.mp (hBU hb)).2 (hAZ ha)
    have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdis
    let Z' := Z ∪ (B ∪ nbr H U B)
    have hZ' : Z'.card ≤ (d + 2) * (A ∪ B).card := calc
      _ ≤ Z.card + (B ∪ nbr H U B).card := Finset.card_union_le _ _
      _ ≤ Z.card + (B.card + (nbr H U B).card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ (d + 2) * (A ∪ B).card := by
        rw [hcard, Nat.mul_add]
        have hb : (d + 2) * B.card = (d + 1) * B.card + B.card := by ring
        omega
    have hnew : P (A ∪ B) := by
      have hBX : B ⊆ X := hBU.trans Finset.sdiff_subset
      refine ⟨Finset.union_subset hAX hBX, ?_, Z', hZ', ?_, ?_⟩
      · rw [hcard]
        omega
      · intro a ha
        rcases Finset.mem_union.mp ha with ha | hb
        · exact Finset.mem_union_left _ (hAZ ha)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb)
      · intro a ha y hy hay
        obtain ⟨hyX, hyZ'⟩ := Finset.mem_sdiff.mp hy
        have hyU : y ∈ U := Finset.mem_sdiff.mpr ⟨hyX,
          fun hyZ => hyZ' (Finset.mem_union_left _ hyZ)⟩
        rcases Finset.mem_union.mp ha with ha | hb
        · exact hno a ha y hyU hay
        · have hyn : y ∈ nbr H U B := Finset.mem_filter.mpr ⟨hyU, a, hb, hay⟩
          exact hyZ' (Finset.mem_union_right _ (Finset.mem_union_right _ hyn))
    have hm := hmax (A ∪ B) hnew
    omega
  obtain ⟨e, he⟩ := sparse
  let edges : Finset (Sym2 W) :=
    (Finset.univ : Finset (Fin L)).image fun i => s((e i).1, (e i).2)
  let F : SimpleGraph W := SimpleGraph.fromEdgeSet (edges : Set (Sym2 W))
  have edge_iff {u v : W} : F.Adj u v ↔ s(u, v) ∈ edges ∧ u ≠ v := by
    simp [F, SimpleGraph.fromEdgeSet, and_comm]
  have hsub : F.edgeSet ⊆ (edges : Set (Sym2 W)) := by
    intro p
    induction p using Sym2.inductionOn with
    | _ u v =>
      intro hp
      have huv : F.Adj u v := by simpa using hp
      exact (edge_iff.mp huv).1
  have hsizeF : F.edgeSet.ncard ≤ L := calc
    _ ≤ (edges : Set (Sym2 W)).ncard := Set.ncard_le_ncard hsub
    _ = edges.card := by simp
    _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
    _ = L := by simp
  have hit (S T : Finset W) (hS : n ≤ S.card) (hT' : n ≤ T.card)
      (hsep : ∀ z ∈ S, z ∉ T) :
      ∃ u ∈ S, ∃ v ∈ T, F.Adj u v := by
    obtain ⟨i, hi, hj⟩ := he S T hS hT'
    have huv : (e i).1 ≠ (e i).2 := by
      intro h
      apply hsep _ hi
      simpa only [h] using hj
    have hiE : s((e i).1, (e i).2) ∈ edges :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact ⟨_, hi, _, hj, edge_iff.mpr ⟨hiE, huv⟩⟩
  have hcol (R : SimpleGraph W) (_hR : R ≤ F) :
      G.IsContained R ∨ G.IsContained (F \ R) := by
    have htot : (Finset.univ : Finset W).card =
        (d + 2) * (b * n + 2 * n) + b * n + n := by
      simp only [Finset.card_univ, W, Fintype.card_fin, N, c]
      ring
    have hredSize : (d + 2) * (b * n) < (Finset.univ : Finset W).card := by
      have hle : (d + 2) * (b * n) ≤ (d + 2) * (b * n + 2 * n) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rcases prune R Finset.univ (b * n) hredSize with h | ⟨A, Z, hAu, hAlow, hAhigh,
        hZ, hAZ, hred⟩
    · exact Or.inl h
    right
    let B : Finset W := Finset.univ \ Z
    have hBlow : b * n ≤ B.card := by
      have hgap := gap (Finset.univ : Finset W) Z
      have hZmax := hZ.trans (Nat.mul_le_mul_left (d + 2) hAhigh)
      change b * n ≤ ((Finset.univ : Finset W) \ Z).card
      omega
    let X := A ∪ B
    have hAX : A ⊆ X := Finset.subset_union_left
    have hBX : B ⊆ X := Finset.subset_union_right
    have hb : b * n = (d + 2) * (4 * n) + n := by dsimp only [b]; ring
    have hblueSize : (d + 2) * (2 * n) < X.card := by
      have hX := hAlow.trans (Finset.card_le_card hAX)
      have hle : (d + 2) * (2 * n) ≤ (d + 2) * (4 * n) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rcases prune (F \ R) X (2 * n) hblueSize with h | ⟨D, K, hDX, hDlow, hDhigh,
        hK, hDK, hblue⟩
    · exact h
    exfalso
    have hD : D.card ≤ 4 * n := by omega
    have hKmax := hK.trans (Nat.mul_le_mul_left (d + 2) hD)
    have ha : n ≤ (A \ K).card := by
      have := gap A K
      omega
    have hb' : n ≤ (B \ K).card := by
      have := gap B K
      omega
    have hsplit : D ⊆ (D ∩ A) ∪ (D ∩ B) := by
      intro z hz
      rcases Finset.mem_union.mp (hDX hz) with hzA | hzB
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzB⟩)
    have hsum := (Finset.card_le_card hsplit).trans (Finset.card_union_le (D ∩ A) (D ∩ B))
    have hsep {z : W} (hzA : z ∈ A) (hzB : z ∈ B) : False :=
      (Finset.mem_sdiff.mp hzB).2 (hAZ hzA)
    have cross {u v : W} (hu : u ∈ A) (hv : v ∈ B) (huv : F.Adj u v) :
        (F \ R).Adj u v := by
      have hno : ¬ R.Adj u v := hred u hu v hv
      have hne := (edge_iff.mp huv).2
      constructor <;> simp [huv, hno, hne]
    by_cases hleft : n ≤ (D ∩ A).card
    · obtain ⟨u, hu, v, hv, huv⟩ := hit (D ∩ A) (B \ K) hleft hb'
        (fun z hz hz' => hsep (Finset.mem_inter.mp hz).2 (Finset.mem_sdiff.mp hz').1)
      obtain ⟨huD, huA⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvB, hvK⟩ := Finset.mem_sdiff.mp hv
      exact hblue u huD v (Finset.mem_sdiff.mpr ⟨hBX hvB, hvK⟩) (cross huA hvB huv)
    · have hright : n ≤ (D ∩ B).card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := hit (D ∩ B) (A \ K) hright ha
        (fun z hz hz' => hsep (Finset.mem_sdiff.mp hz').1 (Finset.mem_inter.mp hz).2)
      obtain ⟨huD, huB⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvA, hvK⟩ := Finset.mem_sdiff.mp hv
      exact hblue u huD v (Finset.mem_sdiff.mpr ⟨hAX hvA, hvK⟩) (cross hvA huB huv.symm).symm
  have hr : sizeRamsey G G ≤ F.edgeSet.ncard := by
    unfold SimpleGraph.sizeRamsey
    apply Nat.sInf_le
    exact ⟨N, F, rfl, hcol⟩
  have hL : L ≤ (q * (2 * c + 1)) * n := calc
    _ ≤ q * (2 * N + n) := by
      dsimp only [L, m]
      exact Nat.mul_le_mul_left q (by omega)
    _ = _ := by dsimp only [N]; ring
  change (sizeRamsey G G : ℝ) ≤ ((q * (2 * c + 1) : ℕ) : ℝ) * (n : ℝ)
  exact_mod_cast (hr.trans (hsizeF.trans hL))

end Erdos559
