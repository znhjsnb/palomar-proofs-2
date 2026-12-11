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
# Erdős Problem 127

*References:*
- [erdosproblems.com/127](https://www.erdosproblems.com/127)
- [Er97b] Erdős, Paul, *Some old and new problems in various branches of combinatorics*. Discrete
  Math. (1997), 227-231.
- [Ed73] Edwards, C. S., *Some extremal properties of bipartite subgraphs*. Canadian J. Math.
  (1973), 475-485.
- [Al96] Alon, Noga, *Bipartite subgraphs*. Combinatorica (1996), 301-311.
-/

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos127

/-- `f m` is the largest `k` such that every graph with `m` edges contains a bipartite subgraph
with at least $\frac{m}{2}+\frac{\sqrt{8m+1}-1}{8}+k$ edges. -/

noncomputable def f (m : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.edgeSet.ncard = m →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (m : ℝ) / 2 + (√(8 * m + 1) - 1) / 8 + k ≤ H.edgeSet.ncard}

/-- Alon [Al96] showed that $f(m)\ll m^{1/4}$ for all $m$. -/
theorem erdos_127.variants.alon_upper : ∃ C : ℝ, ∀ m : ℕ, (f m : ℝ) ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := by
  have flip : ∀ i j : Fin 2, i ≠ j → i ≠ 0 → j = 0 := by decide
  classical
  let T (j : ℕ) := j * (2 * j + 1)
  have step (j : ℕ) : T (j + 1) = T j + 4 * j + 3 := by
    dsimp [T]
    ring
  have locate (s : ℕ) : ∃ j, T j ≤ s ∧ s < T (j + 1) := by
    induction s with
    | zero => exact ⟨0, by norm_num [T], by norm_num [T]⟩
    | succ s ih =>
      obtain ⟨j, hj, hj'⟩ := ih
      by_cases h : s + 1 < T (j + 1)
      · exact ⟨j, Nat.le_trans hj (Nat.le_succ s), h⟩
      · have hn := step (j + 1)
        exact ⟨j + 1, by omega, by omega⟩
  have sqT (j : ℕ) : j ^ 2 ≤ T j := by
    change j ^ 2 ≤ j * (2 * j + 1)
    rw [pow_two]
    exact Nat.mul_le_mul_left j (by omega)
  have twice (j : ℕ) : (2 * j + 1) * ((2 * j + 1) - 1) = 2 * T j := by
    rw [show 2 * j + 1 - 1 = 2 * j by omega]
    dsimp [T]
    ring
  have four (u v : ℕ) : 4 * (u * v) ≤ (u + v) ^ 2 := by
    zify
    nlinarith only [sq_nonneg ((u : ℤ) - v)]
  have witnessGraph (a d m : ℕ) (hm : m ≤ T a + T d) :
      ∃ G : SimpleGraph (Fin (2 * a + 1) ⊕ Fin (2 * d + 1)),
        G.edgeSet.ncard = m ∧ ∀ H ≤ G, H.IsBipartite →
          4 * H.edgeSet.ncard ≤ (2 * a + 1) ^ 2 + (2 * d + 1) ^ 2 := by
    let n := 2 * a + 1
    let t := 2 * d + 1
    let V := Fin n ⊕ Fin t
    let l : Fin n ↪ V := ⟨Sum.inl, by intro i j h; exact Sum.inl.inj h⟩
    let r : Fin t ↪ V := ⟨Sum.inr, by intro i j h; exact Sum.inr.inj h⟩
    let side : V → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let K := SimpleGraph.fromRel (fun x y : V => side x = side y)
    have kadj (u v : V) : K.Adj u v ↔ u ≠ v ∧ side u = side v := by
      have hs : (side u = side v ∨ side v = side u) ↔ side u = side v :=
        ⟨fun h => h.elim id Eq.symm, Or.inl⟩
      simp only [K, SimpleGraph.fromRel, hs] <;> tauto
    have kl (x : Fin n) (y : V) : K.Adj (l x) y ↔ ∃ z, z ≠ x ∧ l z = y := by
      constructor
      · intro h
        obtain ⟨hne, hside⟩ := (kadj _ _).mp h
        cases y with
        | inl j => exact ⟨j, Ne.symm (fun he => hne (congrArg l he)), rfl⟩
        | inr j =>
          change false = true at hside
          cases hside
      · rintro ⟨z, hz, rfl⟩
        exact (kadj _ _).mpr ⟨fun he => (Ne.symm hz) (l.injective he), rfl⟩
    have kr (x : Fin t) (y : V) : K.Adj (r x) y ↔ ∃ z, z ≠ x ∧ r z = y := by
      constructor
      · intro h
        obtain ⟨hne, hside⟩ := (kadj _ _).mp h
        cases y with
        | inl j =>
          change true = false at hside
          cases hside
        | inr j => exact ⟨j, Ne.symm (fun he => hne (congrArg r he)), rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact (kadj _ _).mpr ⟨fun he => (Ne.symm hz) (r.injective he), rfl⟩
    have deg {U : Type} [Fintype U] (e : U ↪ V)
        (h : ∀ x y, K.Adj (e x) y ↔ ∃ z, z ≠ x ∧ e z = y) (x : U) :
        K.degree (e x) = Fintype.card U - 1 := by
      have hs : K.neighborFinset (e x) = (Finset.univ.erase x).map e := by
        apply Finset.ext
        intro y
        simp only [SimpleGraph.mem_neighborFinset, h, Finset.mem_map, Finset.mem_erase,
          Finset.mem_univ, and_true]
      simpa [Finset.card_erase_of_mem] using congrArg Finset.card hs
    have hK : K.edgeFinset.card = T a + T d := by
      have h := K.sum_degrees_eq_twice_card_edges
      rw [Fintype.sum_sum_type] at h
      change Finset.univ.sum (fun i => K.degree (l i)) +
        Finset.univ.sum (fun i => K.degree (r i)) = 2 * K.edgeFinset.card at h
      simp only [deg l kl, deg r kr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h
      change n * (n - 1) + t * (t - 1) = 2 * K.edgeFinset.card at h
      rw [show n * (n - 1) = 2 * T a from twice a,
        show t * (t - 1) = 2 * T d from twice d] at h
      omega
    obtain ⟨S, hS, hmS⟩ : ∃ S ⊆ K.edgeFinset, S.card = m := by
      apply Finset.exists_subset_card_eq
      simpa only [hK] using hm
    have hs {x y : V} (hp : Sym2.mk x y ∈ S) : K.Adj x y := by
      simpa [SimpleGraph.edgeFinset] using hS hp
    let G := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
    have g (x y : V) : G.Adj x y ↔ Sym2.mk x y ∈ S := by
      have hne (hp : Sym2.mk x y ∈ S) : x ≠ y := (hs hp).ne
      have hiff : (Sym2.mk x y ∈ S ∧ x ≠ y) ↔ Sym2.mk x y ∈ S :=
        ⟨And.left, fun hp => ⟨hp, hne hp⟩⟩
      change (Sym2.mk x y ∈ (S : Set (Sym2 V)) ∧ x ≠ y) ↔ Sym2.mk x y ∈ S
      simpa using hiff
    have gset : G.edgeSet = (S : Set (Sym2 V)) := by
      apply Set.ext
      intro p
      induction p using Sym2.inductionOn with
      | _ x y => exact g x y
    refine ⟨G, ?_, ?_⟩
    · calc
        G.edgeSet.ncard = (S : Set (Sym2 V)).ncard :=
          congrArg (fun X : Set (Sym2 V) => X.ncard) gset
        _ = S.card := by simp only [Set.ncard_coe_finset]
        _ = m := hmS
    intro H hHG hBi
    have hHK : H ≤ K := by
      intro x y h
      exact hs ((g x y).mp (hHG h))
    let c : H.Coloring (Fin 2) := Classical.choice hBi
    let A {U : Type} [Fintype U] (e : U ↪ V) : Finset U :=
      Finset.univ.filter fun x => c (e x) = 0
    let E {U : Type} [Fintype U] (e : U ↪ V) : Finset (Sym2 V) :=
      ((A e) ×ˢ ((A e)ᶜ)).image fun p => Sym2.mk (e p.1) (e p.2)
    have cover {U : Type} [Fintype U] (e : U ↪ V) (i j : U)
        (h : H.Adj (e i) (e j)) : Sym2.mk (e i) (e j) ∈ E e := by
      have hd := c.valid h
      apply Finset.mem_image.mpr
      by_cases hi : c (e i) = 0
      · have hj : c (e j) ≠ 0 := fun hj => hd (hi.trans hj.symm)
        refine ⟨(i, j), ?_, rfl⟩
        apply Finset.mem_product.mpr
        simp [A, hi, hj]
      · have hj := flip _ _ hd hi
        refine ⟨(j, i), ?_, ?_⟩
        · apply Finset.mem_product.mpr
          simp [A, hi, hj]
        · apply Sym2.eq_swap
    have hsub : H.edgeSet ⊆ (↑(E l ∪ E r) : Set (Sym2 V)) := by
      intro p
      refine Sym2.inductionOn p ?_
      intro x y h
      have h' : H.Adj x y := h
      cases x with
      | inl i =>
        obtain ⟨j, _, rfl⟩ := (kl i y).mp (hHK h')
        exact Finset.mem_union.mpr (Or.inl (cover l i j h'))
      | inr i =>
        obtain ⟨j, _, rfl⟩ := (kr i y).mp (hHK h')
        exact Finset.mem_union.mpr (Or.inr (cover r i j h'))
    have bound {U : Type} [Fintype U] (e : U ↪ V) :
        4 * (E e).card ≤ (Fintype.card U) ^ 2 := by
      have hp : (A e).card + ((A e)ᶜ).card = Fintype.card U := by
        rw [Finset.card_compl]
        have hu := Finset.card_le_univ (A e)
        omega
      have hE : (E e).card ≤ (A e).card * ((A e)ᶜ).card := by
        calc
          (E e).card ≤ ((A e) ×ˢ ((A e)ᶜ)).card := by apply Finset.card_image_le
          _ = (A e).card * ((A e)ᶜ).card := by apply Finset.card_product
      calc
        4 * (E e).card ≤ 4 * ((A e).card * ((A e)ᶜ).card) :=
          Nat.mul_le_mul_left 4 hE
        _ ≤ ((A e).card + ((A e)ᶜ).card) ^ 2 := four _ _
        _ = _ := by rw [hp]
    have hc : H.edgeSet.ncard ≤ (E l ∪ E r).card := by
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub
    calc
      4 * H.edgeSet.ncard ≤ 4 * ((E l).card + (E r).card) :=
        Nat.mul_le_mul_left _ (hc.trans (Finset.card_union_le _ _))
      _ = 4 * (E l).card + 4 * (E r).card := by rw [Nat.mul_add]
      _ ≤ _ := by
        simpa only [Fintype.card_fin] using Nat.add_le_add (bound l) (bound r)
  refine ⟨10, fun m => ?_⟩
  let q := (m : ℝ) ^ (1 / 4 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg m) _
  suffices h : f m ≤ ⌊10 * q⌋₊ by
    calc
      (f m : ℝ) ≤ (⌊10 * q⌋₊ : ℕ) := by exact_mod_cast h
      _ ≤ 10 * q := Nat.floor_le (by positivity)
  unfold f
  apply csSup_le'
  intro k hk
  apply Nat.le_floor
  by_cases hm : m = 0
  · obtain ⟨H, h, _, he⟩ := hk Unit ⊥ (by simp [hm])
    have h' : H = ⊥ := le_antisymm h bot_le
    exact (show (k : ℝ) ≤ 0 by simpa [hm, h'] using he).trans (by positivity)
  obtain ⟨a, ha, ha'⟩ := locate m
  obtain ⟨b, hb, hb'⟩ := locate (m - T a)
  have hab : T a + T b ≤ m := by omega
  have hfill : m ≤ T a + T (b + 1) := by omega
  have hbsq : b ^ 2 ≤ 4 * a + 3 := by
    have hd := step a
    have hs := sqT b
    omega
  have cap : (2 * a + 1) ^ 2 + (2 * (b + 1) + 1) ^ 2 ≤
      2 * m + 2 * a + 10 * b + 10 := by
    calc
      _ = 2 * (T a + T b) + 2 * a + 10 * b + 10 := by
        dsimp [T]
        ring
      _ ≤ _ := by omega
  obtain ⟨G, hG, hcut⟩ := witnessGraph a (b + 1) m hfill
  obtain ⟨H, hHG, hBi, he⟩ := hk _ G hG
  have hn : 4 * (H.edgeSet.ncard : ℝ) ≤
      2 * (m : ℝ) + 2 * (a : ℝ) + 10 * (b : ℝ) + 10 := by
    exact_mod_cast (hcut H hHG hBi).trans cap
  have hsqrt : (4 * a + 1) ^ 2 ≤ 8 * m + 1 := by
    calc
      _ = 8 * T a + 1 := by
        dsimp [T]
        ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 8 ha) 1
  have hroot : 4 * (a : ℝ) + 1 ≤ √(8 * (m : ℝ) + 1) := by
    calc
      _ = √((4 * (a : ℝ) + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast hsqrt)
  have hq1 : 1 ≤ q :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) (by norm_num)
  have hq4 : q ^ 4 = (m : ℝ) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have haq : (a : ℝ) ≤ q ^ 2 := by
    apply (sq_le_sq₀ (Nat.cast_nonneg a) (sq_nonneg q)).mp
    calc
      (a : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast (sqT a).trans ha
      _ = q ^ 4 := hq4.symm
      _ = (q ^ 2) ^ 2 := by ring
  have hq2 : 1 ≤ q ^ 2 := by
    simpa only [pow_two, one_mul] using
      mul_le_mul hq1 hq1 (zero_le_one : (0 : ℝ) ≤ 1) hq
  have hbq : (b : ℝ) ≤ 3 * q := by
    apply (sq_le_sq₀ (Nat.cast_nonneg b) (show 0 ≤ 3 * q by positivity)).mp
    calc
      (b : ℝ) ^ 2 ≤ 4 * (a : ℝ) + 3 := by exact_mod_cast hbsq
      _ ≤ 9 * q ^ 2 := by linarith only [haq, hq2]
      _ = (3 * q) ^ 2 := by ring
  push_cast [hG] at he
  linarith only [he, hn, hroot, hbq, hq1]

end Erdos127
