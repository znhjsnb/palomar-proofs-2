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
# Erdős Problem 193

References:
- [erdosproblems.com/193](https://www.erdosproblems.com/193)
- [ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
  theory. Monographies de L'Enseignement Mathematique (1980).
- [GeRa79] Gerver, Joseph L. and Ramsey, L. Thomas, "On certain sequences of lattice points."
  Pacific J. Math. (1979), 357-363.
- [CaKa26] Cambie, Stijn and Kalviainen, Erik, "An infinite small-step Z³-walk with no
  collinear triple." [arXiv:2609.01766](https://arxiv.org/abs/2609.01766).
-/

@[expose] public section

open Set

namespace Erdos193

/-- An $S$-walk is a sequence where every difference is in $S$. -/

def IsSWalk {V : Type*} [AddCommGroup V] (S : Set V) (a : ℕ → V) : Prop :=
  ∀ n, a (n + 1) - a n ∈ S

/-- True if set $A$ contains 3 distinct collinear points over $R$. -/
def HasCollinearTriple (R) {V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V] (A : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear R ({x, y, z} : Set V)

/--
[GeRa79] showed that the answer is yes for $\mathbb{Z}^2$
-/
theorem erdos_193_z2 :
    ∀ S : Set (Fin 2 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 2 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℚ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 2 → ℚ)) := by
  classical
  intro S hS a ha hA
  by_contra hn
  let Q (x : Fin 2 → ℤ) (i : Fin 2) : ℚ := x i
  let L (v : ℤ × ℤ) (x : Fin 2 → ℤ) := v.1 * x 0 + v.2 * x 1
  have hQ : Function.Injective Q := by
    intro x y h
    funext i
    simpa only [Q, Int.cast_inj] using (congrFun h i)
  have qm {x : Fin 2 → ℤ} (h : x ∈ range a) : Q x ∈ range (fun n => Q (a n)) := by
    obtain ⟨n, rfl⟩ := h
    exact ⟨n, rfl⟩
  have col (v : ℤ × ℤ) (hv : v ≠ 0) (x y z : Fin 2 → ℤ)
      (hy : L v y = L v x) (hz : L v z = L v x) :
      Collinear ℚ ({Q x, Q y, Q z} : Set (Fin 2 → ℚ)) := by
    have hd : (v.1 : ℚ) ^ 2 + (v.2 : ℚ) ^ 2 ≠ 0 := by
      have h : (v.1 : ℚ) ≠ 0 ∨ (v.2 : ℚ) ≠ 0 := by
        by_contra! h
        exact hv (Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2))
      rcases h with h | h <;> positivity
    have param (b : Fin 2 → ℤ) (hb : L v b = L v x) :
        ∃ t : ℚ, Q b = t • ![(v.2 : ℚ), -(v.1 : ℚ)] +ᵥ Q x := by
      have he : (v.1 : ℚ) * b 0 + (v.2 : ℚ) * b 1 =
          (v.1 : ℚ) * x 0 + (v.2 : ℚ) * x 1 := by exact_mod_cast hb
      refine ⟨(((b 0 : ℚ) - x 0) * v.2 - ((b 1 : ℚ) - x 1) * v.1) /
        ((v.1 : ℚ) ^ 2 + (v.2 : ℚ) ^ 2), ?_⟩
      funext i
      fin_cases i
      · change (b 0 : ℚ) = _ / ((v.1 : ℚ) ^ 2 + (v.2 : ℚ) ^ 2) * v.2 + x 0
        field_simp [hd] <;> linear_combination (v.1 : ℚ) * he
      · change (b 1 : ℚ) = _ / ((v.1 : ℚ) ^ 2 + (v.2 : ℚ) ^ 2) * (-(v.1 : ℚ)) + x 1
        field_simp [hd] <;> linear_combination (v.2 : ℚ) * he
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨Q x, ![(v.2 : ℚ), -(v.1 : ℚ)], fun b hb => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl
    · exact param x rfl
    · exact param y hy
    · exact param z hz
  have fiber (v : ℤ × ℤ) (hv : v ≠ 0) (c : ℤ) :
      ∃ x y : Fin 2 → ℤ, ∀ z ∈ range a, L v z = c → z = x ∨ z = y := by
    by_cases hx : ∃ x ∈ range a, L v x = c
    · obtain ⟨x, hx, hxc⟩ := hx
      by_cases hy : ∃ y ∈ range a, L v y = c ∧ y ≠ x
      · obtain ⟨y, hy, hyc, hyx⟩ := hy
        refine ⟨x, y, fun z hz hzc => ?_⟩
        by_contra! h
        exact hn ⟨Q x, qm hx, Q y, qm hy, Q z, qm hz, hQ.ne hyx.symm,
          hQ.ne h.2.symm, hQ.ne h.1.symm, col v hv x y z (hyc.trans hxc.symm)
            (hzc.trans hxc.symm)⟩
      · refine ⟨x, x, fun z hz hc => Or.inl ?_⟩
        by_contra h
        exact hy ⟨z, hz, hc, h⟩
    · exact ⟨0, 0, fun z hz hc => (hx ⟨z, hz, hc⟩).elim⟩
  have strip (v : ℤ × ℤ) (hv : v ≠ 0) (d : ℕ) :
      ∃ F : Finset (Fin 2 → ℤ), F.card ≤ 2 * (2 * d + 1) ∧
        ∀ z ∈ range a, |L v z| ≤ (d : ℤ) → z ∈ F := by
    choose f g hg using fiber v hv
    let I := Finset.Icc (-(d : ℤ)) (d : ℤ)
    have hc : I.card = 2 * d + 1 := by simp [I, Int.card_Icc] <;> omega
    refine ⟨I.image f ∪ I.image g, ?_, ?_⟩
    · have h₁ : (I.image f).card ≤ I.card := Finset.card_image_le
      have h₂ : (I.image g).card ≤ I.card := Finset.card_image_le
      have hu := Finset.card_union_le (I.image f) (I.image g)
      omega
    · intro z hz h
      have hm : L v z ∈ I := Finset.mem_Icc.mpr (abs_le.mp h)
      rcases hg (L v z) z hz rfl with he | he
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, he.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hm, he.symm⟩)
  let r (x : Fin 2 → ℤ) := (x 0).natAbs + (x 1).natAbs
  have cast_r (x) : (r x : ℤ) = |x 0| + |x 1| := by simp [r, Int.natCast_natAbs]
  have unb (N : ℕ) : ∃ i, N ≤ r (a i) := by
    by_contra! h
    obtain ⟨F, _, hF⟩ := strip (1, 0) (by decide) N
    apply hA
    apply F.finite_toSet.subset
    rintro _ ⟨i, rfl⟩
    apply hF _ ⟨i, rfl⟩
    have hi : (r (a i) : ℤ) < N := by exact_mod_cast h i
    rw [cast_r] at hi
    have h₁ := abs_nonneg (a i 1)
    simp only [L, one_mul, zero_mul, add_zero]
    omega
  obtain ⟨M, hM⟩ := (hS.image r).bddAbove
  have step (i : ℕ) : r (a (i + 1)) ≤ r (a i) + M := by
    have h := hM (Set.mem_image_of_mem r (ha i))
    have coord (j : Fin 2) : (a (i + 1) j).natAbs ≤
        (a (i + 1) j - a i j).natAbs + (a i j).natAbs := by
      simpa only [sub_add_cancel] using Int.natAbs_add_le (a (i + 1) j - a i j) (a i j)
    have h₀ := coord 0
    have h₁ := coord 1
    simp only [r, Pi.sub_apply] at h ⊢
    omega
  have stable (v : ℤ × ℤ) : ∃ K : ℕ, ∀ i, K < r (a i) →
      (0 ≤ L v (a i) ↔ 0 ≤ L v (a (i + 1))) := by
    by_cases hv : v = 0
    · subst v
      exact ⟨0, fun i _ => by simp [L]⟩
    obtain ⟨D, hD⟩ := (hS.image (fun z => (L v z).natAbs)).bddAbove
    obtain ⟨F, _, hF⟩ := strip v hv D
    obtain ⟨K, hK⟩ := (F.finite_toSet.image r).bddAbove
    refine ⟨K, fun i hi => ?_⟩
    have hh := hD (Set.mem_image_of_mem (fun z => (L v z).natAbs) (ha i))
    have he : L v (a (i + 1) - a i) = L v (a (i + 1)) - L v (a i) := by
      simp only [L, Pi.sub_apply]
      ring
    change (L v (a (i + 1) - a i)).natAbs ≤ D at hh
    rw [he] at hh
    have hd : |L v (a (i + 1)) - L v (a i)| ≤ (D : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh
    have hout : ¬ |L v (a i)| ≤ (D : ℤ) := fun h =>
      hi.not_ge (hK ⟨a i, hF _ ⟨i, rfl⟩ h, rfl⟩)
    rw [abs_le] at hd hout
    omega
  let C := M + r (a 0) + 1
  have intervals (n : ℕ) : ∃ s e : ℕ, s ≤ e ∧ r (a s) ≤ 2 * (C * (n + 1)) ∧
      10 * (C * (n + 1)) ≤ r (a e) ∧ ∀ i, s ≤ i → i ≤ e →
        n < r (a i) ∧ r (a i) ≤ 11 * (C * (n + 1)) := by
    let T := C * (n + 1)
    obtain ⟨hnT, hMT, haT, hT⟩ : n ≤ T ∧ M ≤ T ∧ r (a 0) ≤ T ∧ 0 < T := by
      simp only [T, C, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    have h := unb (10 * T)
    let e := Nat.find h
    have he : 10 * T ≤ r (a e) := Nat.find_spec h
    have pre (i) (hi : i < e) : r (a i) < 10 * T := lt_of_not_ge (Nat.find_min h hi)
    have he₀ : e ≠ 0 := by intro hz; rw [hz] at he; omega
    have top (i) (hi : i ≤ e) : r (a i) ≤ 11 * T := by
      by_cases hi' : i < e
      · have := pre i hi'
        omega
      rw [show i = e by omega]
      have hp := pre (e - 1) (by omega)
      have hs := step (e - 1)
      rw [show e - 1 + 1 = e by omega] at hs
      omega
    let F := (Finset.range (e + 1)).filter (fun i => r (a i) ≤ T)
    have hF : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haT⟩⟩
    let j := F.max' hF
    have hj : j ∈ F := F.max'_mem hF
    obtain ⟨hjr, hjt⟩ := Finset.mem_filter.mp hj
    have hjle := Finset.mem_range.mp hjr
    have hjlt : j < e := by
      by_contra! hge
      rw [show j = e by omega] at hjt
      omega
    refine ⟨j + 1, e, by omega, ?_, he, ?_⟩
    · have hs := step j
      change r (a (j + 1)) ≤ 2 * T
      omega
    · intro i hji hie
      refine ⟨?_, top i hie⟩
      by_contra! hle
      have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have hij : i ≤ j := F.le_max' i hiF
      omega
  choose s e hI using intervals
  let pos (n : ℕ) (v : ℤ × ℤ) := ∀ i, s n ≤ i → i ≤ e n → 0 ≤ L v (a i)
  have sign (v : ℤ × ℤ) : ∀ᶠ n : ℕ in Filter.atTop, pos n v ∨ pos n (-v) := by
    obtain ⟨K, hK⟩ := stable v
    filter_upwards [Filter.eventually_ge_atTop K] with n hnK
    have same (i) (hi : s n ≤ i) : i ≤ e n →
        (0 ≤ L v (a (s n)) ↔ 0 ≤ L v (a i)) := by
      induction i, hi using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro hj
        exact (ih (by omega)).trans
          (hK i (lt_of_le_of_lt hnK ((hI n).2.2.2 i hi (by omega)).1))
    by_cases hs : 0 ≤ L v (a (s n))
    · exact Or.inl fun i hi hj => (same i hi hj).1 hs
    · refine Or.inr fun i hi hj => ?_
      have hh := mt (same i hi hj).2 hs
      have he : L (-v) (a i) = -L v (a i) := by dsimp [L]; ring
      rw [he]
      omega
  let det (u v : ℤ × ℤ) := u.1 * v.2 - u.2 * v.1
  have sub (u v : ℤ × ℤ) (z) : L (u - v) z = L u z - L v z := by dsimp [L]; ring
  have narrow (k : ℕ) : ∀ u v, det u v ≠ 0 →
      ∀ᶠ n : ℕ in Filter.atTop, pos n u → pos n v →
        ∃ w : ℤ × ℤ, w ≠ 0 ∧ pos n w ∧ ∀ i, s n ≤ i → i ≤ e n →
          L w (a i) ≤ L u (a i) ∧ (k : ℤ) * L w (a i) ≤ L u (a i) + L v (a i) := by
    induction k with
    | zero =>
      intro u v hd
      apply Filter.Eventually.of_forall
      intro n hu hv
      refine ⟨u, ?_, hu, fun i hi hj => ⟨le_rfl, ?_⟩⟩
      · rintro rfl
        simpa [det] using hd
      · simpa using add_nonneg (hu i hi hj) (hv i hi hj)
    | succ k ih =>
      intro u v hd
      have h₁ : det u (v - u) ≠ 0 := by
        rwa [show det u (v - u) = det u v by dsimp [det]; ring]
      have h₂ : det v (u - v) ≠ 0 := by
        rw [show det v (u - v) = -det u v by dsimp [det]; ring]
        exact neg_ne_zero.mpr hd
      filter_upwards [ih u (v - u) h₁, ih v (u - v) h₂, sign (v - u)] with n h₁' h₂' hs
      intro hu hv
      rcases hs with hs | hs
      · obtain ⟨w, hw, hp, hh⟩ := h₁' hu hs
        refine ⟨w, hw, hp, fun i hi hj => ?_⟩
        obtain ⟨hl, hb⟩ := hh i hi hj
        rw [sub] at hb
        exact ⟨hl, by simp only [Nat.cast_succ, add_mul, one_mul]; omega⟩
      · have hs' : pos n (u - v) := by simpa only [neg_sub] using hs
        obtain ⟨w, hw, hp, hh⟩ := h₂' hv hs'
        refine ⟨w, hw, hp, fun i hi hj => ?_⟩
        obtain ⟨hl, hb⟩ := hh i hi hj
        have hle := hs' i hi hj
        rw [sub] at hb hle
        exact ⟨by omega, by simp only [Nat.cast_succ, add_mul, one_mul]; omega⟩
  have travel (F : Finset (Fin 2 → ℤ)) (b d : ℕ) (hbd : b ≤ d)
      (hm : ∀ i, b ≤ i → i ≤ d → a i ∈ F) : r (a d) - r (a b) ≤ F.card * M := by
    let U := F.biUnion (fun z => Finset.Ico (r z) (r z + M))
    have cov (j : ℕ) (hj : b ≤ j) : j ≤ d → Finset.Ico (r (a b)) (r (a j)) ⊆ U := by
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        intro hd t ht
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
        by_cases hlt : t < r (a j)
        · exact ih (by omega) (Finset.mem_Ico.mpr ⟨hlo, hlt⟩)
        · have hs := step j
          exact Finset.mem_biUnion.mpr ⟨a j, hm j hj (by omega),
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    calc
      r (a d) - r (a b) = (Finset.Ico (r (a b)) (r (a d))).card := by simp
      _ ≤ U.card := Finset.card_le_card (cov d hbd le_rfl)
      _ ≤ F.sum (fun z => (Finset.Ico (r z) (r z + M)).card) := by apply Finset.card_biUnion_le
      _ = F.card * M := by simp [nsmul_eq_mul]
  have sector (p q : ℤ) (hp : |p| = 1) (hq : |q| = 1) :
      ∀ᶠ n : ℕ in Filter.atTop, pos n (p, 0) → pos n (0, q) → False := by
    have hp' : p ≠ 0 := by rintro rfl; norm_num at hp
    have hq' : q ≠ 0 := by rintro rfl; norm_num at hq
    have hd : det (p, 0) (0, q) ≠ 0 := by simpa [det] using mul_ne_zero hp' hq'
    filter_upwards [narrow (11 * C) (p, 0) (0, q) hd] with n hc
    intro hu hv
    obtain ⟨w, hw, hwpos, hk⟩ := hc hu hv
    obtain ⟨F, hcard, hF⟩ := strip w hw (n + 1)
    obtain ⟨hse, hs, he, hr⟩ := hI n
    have mem (i) (hi : s n ≤ i) (hj : i ≤ e n) : a i ∈ F := by
      apply hF _ ⟨i, rfl⟩
      rw [abs_of_nonneg (hwpos i hi hj)]
      have hrad : (r (a i) : ℤ) ≤ 11 * ((C : ℤ) * ((n : ℤ) + 1)) := by
        exact_mod_cast (hr i hi hj).2
      have hdom : L (p, 0) (a i) + L (0, q) (a i) ≤ (r (a i) : ℤ) := by
        rw [cast_r]
        simpa [L, abs_mul, hp, hq] using
          add_le_add (le_abs_self (p * a i 0)) (le_abs_self (q * a i 1))
      have hb := (hk i hi hj).2
      by_contra! bad
      have hpos : (0 : ℤ) < 11 * (C : ℤ) := by dsimp [C]; positivity
      have hbad := mul_lt_mul_of_pos_left bad hpos
      push_cast at hb hbad
      linarith only [hb, hdom, hrad, hbad]
    have hdist : 8 * (C * (n + 1)) ≤ r (a (e n)) - r (a (s n)) := by omega
    have hle := hdist.trans ((travel F _ _ hse mem).trans (Nat.mul_le_mul_right M hcard))
    dsimp [C] at hle
    nlinarith only [hle, Nat.zero_le (M * n), Nat.zero_le (r (a 0) * n),
      Nat.zero_le M, Nat.zero_le n, Nat.zero_le (r (a 0))]
  have hf : ∀ᶠ n : ℕ in Filter.atTop, False := by
    filter_upwards [sign (1, 0), sign (0, 1), sector 1 1 (by decide) (by decide),
      sector 1 (-1) (by decide) (by decide), sector (-1) 1 (by decide) (by decide),
      sector (-1) (-1) (by decide) (by decide)] with n hx hy hpp hpn hnp hnn
    change pos n (1, 0) ∨ pos n (-1, 0) at hx
    change pos n (0, 1) ∨ pos n (0, -1) at hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hpp hx hy
    · exact hpn hx hy
    · exact hnp hx hy
    · exact hnn hx hy
  exact hf.exists.elim fun _ h => h

-- TODO(jeangud): For $\mathbb{Z}^3$ the largest number of collinear points can be bounded [GeRa79].

end Erdos193
