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
# Erdős Problem 318

*References:*
  - [erdosproblems.com/318](https://www.erdosproblems.com/318)
  - [ErSt75] Erdős, P. and Straus, E. G., Solution to Problem 387. Nieuw Arch. Wisk. (1975), 183.
  - [Sa75] Sattler, R., Solution to Problem 387. Nieuw Arch. Wisk. (1975), 184-189.
  - [Sa82b] Sattler, R., On Erdős property P₁ for the arithmetical sequence. Nederl. Akad. Wetensch.
    Indag. Math. (1982), 347--352.
  - [ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
    theory. Monographies de L'Enseignement Mathematique (1980).
  - [La26] D. Larsen, [Erdős problem 318](https://github.com/Larsen-Daniel/Erdos-318/blob/main/318.pdf) (2026)
-/

@[expose] public section


namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Filter.Tendsto (fun (b : β) => S.partialDensity A b) Filter.atTop (nhds α)

def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, S.HasDensity α A

def IsAPOfLengthWith {α : Type*} [AddCommMonoid α]
    (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def IsAPOfLength {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end Set

open Set Real

namespace Erdos318

/-- A set `A : Set ℕ` is said to have property `P₁` if for any nonconstant sequence
`f : A → {-1, 1}`, one can always select a finite, nonempty subset `S ⊆ A \ {0}` such that
`∑ n ∈ S, fₙ / n = 0`. This is defined in [Sa82b]. -/

def P₁ (A : Set ℕ) : Prop := ∀ (f : ℕ → ℝ),
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => - 1) →
  Set.range f ⊆ {1, -1} →
  ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0

/-- The set of squares does not have property `P₁`. -/
theorem erdos_318.variants.squares : ¬ P₁ ({n | IsSquare n}) := by
  simp only [P₁, not_forall, not_exists, not_and]
  -- Consider the function `f` that sends `1` to `1` and sends all other numbers to `-1`.
  refine ⟨fun n => if n = 1 then 1 else - 1, fun h => ?_, fun h => ?_,
    fun x ⟨y, hy⟩ => ?_, fun S h hs => ?_⟩
  · have : (- 1 : ℝ) = 1 := by simpa using congr_fun h ⟨4, ⟨⟨2, by grind⟩, by grind⟩⟩
    grind
  · have : 1 = (- 1 : ℝ) := by simpa using congr_fun h ⟨1, ⟨IsSquare.one, by grind⟩⟩
    grind
  · by_cases x = 1 <;> grind
  -- Consider two cases: `1 ∈ S` or `1 ∉ S`. In the first case, the finite sum over `S` is bounded
  -- below by `1 - (π ^ 2 / 6 - 1)`, which is positive. In the second case, the finite sum over `S`
  -- is negative.
  by_cases h1 : 1 ∈ S
  · rw [Finset.sum_eq_add_sum_sdiff_singleton 1 _ (by simp [h1]), Finset.sum_congr rfl
      (g := fun n : ℕ => (- 1 : ℝ) / n)]
    · simp only [↓reduceIte, Nat.cast_one, div_self one_ne_zero, ← ne_eq, div_eq_mul_one_div
        (- 1 : ℝ), ← Finset.mul_sum, neg_one_mul (∑ x ∈ S \ {1}, 1 / (x : ℝ)), ← sub_eq_add_neg]
      apply ne_of_gt
      calc
      _ < 1 - (π ^ 2 / 6 - 1) := by
        have : π ^ 2 < 3.15 ^ 2 := by gcongr; exact Real.pi_lt_d2
        linarith
      _ = 1 - (∑' n : ℕ, 1 / (n : ℝ) ^ 2 - 1) := by congr; exact hasSum_zeta_two.tsum_eq.symm
      _ ≤ 1 - ∑ n ∈ S \ {1}, 1 / (n : ℝ) := by
        gcongr
        have : 1 = 1 / ((1 : ℕ) : ℝ) := by norm_cast; grind
        nth_rewrite 3 [this]
        rw [le_sub_iff_add_le, ← Finset.sum_eq_sum_sdiff_singleton_add h1]
        let S' := S.preimage (· ^ 2) (Function.Injective.injOn
          (Nat.pow_left_injective (by decide)))
        have hS' : S'.map ⟨(· ^ 2), Nat.pow_left_injective (by decide)⟩ = S := by
          apply Finset.coe_injective
          have h : (S : Set ℕ) ⊆ Set.range (· ^ 2) :=
            hs.trans (by simp [isSquare_iff_exists_sq, Set.subset_def])
          simpa [S', Set.image_preimage_eq_iff] using h
        rw [← hS', Finset.sum_map, Function.Embedding.coeFn_mk]
        simpa [Nat.cast_pow] using Summable.sum_le_tsum S' (fun _ _ => by positivity) (by simp)
    · intro _ _; grind
  · suffices ∑ n ∈ S, (fun n ↦ if n = 1 then 1 else - 1) n / (n : ℝ) < 0 from by linarith
    refine Finset.sum_neg (fun p hp => ?_) h
    have : p ≠ 1 := by grind
    simp_all [neg_div, zero_lt_iff, (not_iff_not.2 mem_singleton_iff).1 (hs hp).2]

/--
Does the set of squares excluding 1 have property `P₁`?

Larsen [La26] proved that this set does have property `P₁`.
-/
theorem erdos_318.parts.ii : P₁ ({n | IsSquare n} \ {1}) := by
  classical
  intro f hp hm hr
  have sign (n : ℕ) : f n = 1 ∨ f n = -1 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hr (Set.mem_range_self n)
  let A : Set ℕ := ({n | IsSquare n} \ {1}) \ {0}
  have witness (c : ℝ) (hc : f ∘ (Subtype.val : A → ℕ) ≠ fun _ => c) :
      ∃ n : ℕ, 2 ≤ n ∧ f (n ^ 2) ≠ c := by
    by_contra! h
    apply hc
    funext x
    obtain ⟨n, hn⟩ := (show IsSquare x.val from x.2.1.1)
    have he : x.val = n ^ 2 := by grind [pow_two]
    have h0 : x.val ≠ 0 := x.2.2
    have h1 : x.val ≠ 1 := x.2.1.2
    change f x.val = c
    rw [he]
    apply h
    by_contra! hlt
    interval_cases n <;> simp_all
  obtain ⟨a, ha, hna⟩ := witness (-1) hm
  obtain ⟨b, hb, hnb⟩ := witness 1 hp
  have hfa := (sign (a ^ 2)).resolve_right hna
  have hfb := (sign (b ^ 2)).resolve_left hnb
  let mass (s : Finset ℕ) := ∑ i ∈ s, i ^ 2
  let covers (s : Finset ℕ) (l w : ℕ) :=
    ∀ j ≤ w, ∃ u ⊆ s, mass u = l + j
  have mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
    Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)
  have scale (s : Finset ℕ) (k : ℕ) (hk : 0 < k) :
      mass (s.image (· * k)) = mass s * k ^ 2 := by
    dsimp only [mass]
    rw [Finset.sum_image]
    · simp only [mul_pow, Finset.sum_mul]
    · intro i _ j _ he
      exact mul_right_cancel₀ hk.ne' he
  have extend {s : Finset ℕ} {l w i : ℕ} (hs : covers s l w) (hi : i ∉ s)
      (hw : i ^ 2 ≤ w + 1) : covers (insert i s) l (w + i ^ 2) := by
    intro j hj
    by_cases h : j ≤ w
    · obtain ⟨u, hu, he⟩ := hs j h
      exact ⟨u, hu.trans (Finset.subset_insert _ _), he⟩
    · obtain ⟨u, hu, he⟩ := hs (j - i ^ 2) (by omega)
      refine ⟨insert i u, Finset.insert_subset_insert _ hu, ?_⟩
      have hn : i ∉ u := fun hx => hi (hu hx)
      rw [show mass (insert i u) = i ^ 2 + mass u by simp [mass, hn], he]
      omega
  let R := Nat.factorial 71 * a * b
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hR : 0 < R := by dsimp [R]; positivity
  have fac {x : ℕ} (hx : 0 < x) (hx' : x ≤ 71) : x ∣ R :=
    (Nat.dvd_factorial hx hx').trans ⟨a * b, by dsimp [R]; ring⟩
  let B (j : ℕ) := (R * 2 ^ j).divisors.filter (fun i => 49 ≤ i ∧ ¬71 ∣ i)
  have bmem {i j : ℕ} : i ∈ B j ↔ i ∣ R * 2 ^ j ∧ 49 ≤ i ∧ ¬71 ∣ i := by
    have hz : R * 2 ^ j ≠ 0 := by positivity
    simp [B, Nat.mem_divisors, hz]
  have digit (j : ℕ) (hj : j < 4) :
      ∃ u ⊆ Finset.Icc 49 70, mass u = 17369 + j := by
    interval_cases j
    · exact ⟨{70, 54, 52, 60, 57}, by decide, by decide⟩
    · exact ⟨{49, 50, 54, 52, 60, 57}, by decide, by decide⟩
    · exact ⟨{70, 55, 51, 59, 58}, by decide, by decide⟩
    · exact ⟨{49, 50, 55, 51, 59, 58}, by decide, by decide⟩
  have seed (j : ℕ) : ∃ l, covers (B j) l (4 ^ j - 1) := by
    induction j with
    | zero =>
      refine ⟨0, ?_⟩
      intro m hm'
      have : m = 0 := by simpa using hm'
      subst m
      exact ⟨∅, Finset.empty_subset _, by simp [mass]⟩
    | succ j ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨4 * l + 17369, ?_⟩
      intro m hm'
      rw [pow_succ] at hm'
      have hpow : 0 < 4 ^ j := by positivity
      obtain ⟨u, hu, he⟩ := hl (m / 4) (by omega)
      obtain ⟨v, hv, he'⟩ := digit (m % 4) (by omega)
      have hd : Disjoint (u.image (· * 2)) v := by
        apply Finset.disjoint_left.mpr
        intro x hx hvx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have := (bmem.mp (hu hi)).2.1
        have := (Finset.mem_Icc.mp (hv hvx)).2
        omega
      refine ⟨u.image (· * 2) ∪ v, ?_, ?_⟩
      · intro x hx
        apply bmem.mpr
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hdiv, h49, hn⟩ := bmem.mp (hu hi)
          rw [pow_succ, ← mul_assoc]
          exact ⟨mul_dvd_mul hdiv (dvd_refl 2), by omega, fun h =>
            ((show Nat.Prime 71 by decide).dvd_mul.mp h).elim hn (by decide)⟩
        · obtain ⟨h49, h70⟩ := Finset.mem_Icc.mp (hv hx)
          have hdiv : x ∣ R := fac (by omega) (by omega)
          refine ⟨hdiv.trans ⟨2 ^ (j + 1), rfl⟩, h49, fun h => ?_⟩
          have := Nat.le_of_dvd (by omega : 0 < x) h
          omega
      · calc
          mass (u.image (· * 2) ∪ v) = mass (u.image (· * 2)) + mass v :=
            Finset.sum_union hd
          _ = _ := by rw [scale _ _ (by decide), he, he']; omega
  have powLarge (n : ℕ) : n < 4 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  let J := (315 * R) ^ 2
  let S := B J
  let W := 4 ^ J - 1
  obtain ⟨l, hl⟩ := seed J
  let K := J + mass S + 2
  let H := R * 2 ^ K
  let N := 2520 * H
  have hH : 0 < H := by dsimp [H]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have layer {j : ℕ} (hj : j ≤ K) : R * 2 ^ j ∣ H :=
    mul_dvd_mul (dvd_refl R) (pow_dvd_pow _ hj)
  have primeLayer (j : ℕ) : 71 ∣ R * 2 ^ j :=
    (fac (x := 71) (by decide) (by decide)).trans ⟨2 ^ j, rfl⟩
  let D := N.divisors.filter (fun i => 2 ≤ i ∧ 2 * i ≤ N)
  have dmem {i : ℕ} : i ∈ D ↔ i ∣ N ∧ 2 ≤ i ∧ 2 * i ≤ N := by
    simp [D, Nat.mem_divisors, hN.ne']
  have hSD : S ⊆ D := by
    intro i hi
    obtain ⟨hdiv, h49, _⟩ := bmem.mp (show i ∈ B J from hi)
    have hd := hdiv.trans (layer (by dsimp [K]; omega : J ≤ K))
    have := Nat.le_of_dvd hH hd
    exact dmem.mpr ⟨hd.trans ⟨2520, Nat.mul_comm _ _⟩, by omega, by dsimp [N]; omega⟩
  let width (t : Finset ℕ) := W + mass (t \ S)
  let F := D.powerset.filter (fun t => S ⊆ t ∧ covers t l (width t))
  have hS : S ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSD, fun _ h => h, ?_⟩
    simpa [width, mass, S, W] using hl
  obtain ⟨T, hT, hmax⟩ := F.exists_max_image Finset.card ⟨S, hS⟩
  obtain ⟨hTD, hST, hcov⟩ : T ⊆ D ∧ S ⊆ T ∧ covers T l (width T) := by
    simpa only [F, Finset.mem_filter, Finset.mem_powerset] using hT
  have closed {i : ℕ} (hi : i ∈ D) (hw : i ^ 2 ≤ width T) : i ∈ T := by
    by_contra hn
    have hnS : i ∉ S := fun h => hn (hST h)
    have he : insert i T \ S = insert i (T \ S) := by
      ext x
      by_cases hx : x = i <;> simp [hx, hnS]
    have hw' : width (insert i T) = width T + i ^ 2 := by
      have hd : i ∉ T \ S := fun hx => hn (Finset.mem_sdiff.mp hx).1
      simp only [width, he, mass, Finset.sum_insert hd]
      ac_rfl
    have hFT : insert i T ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        hST.trans (Finset.subset_insert _ _), ?_⟩
      · intro x hx
        exact (Finset.mem_insert.mp hx).elim (fun h => h ▸ hi) (fun h => hTD h)
      · rw [hw']
        exact extend hcov hn (by omega)
    have hcard := hmax (insert i T) hFT
    simp [hn] at hcard <;> omega
  let v : Finset ℕ := {90, 105, 120, 126, 140, 168, 180, 210, 252, 280, 315, 420, 630, 840}
  have hv : ∀ i ∈ v, 2 ≤ i ∧ 2 * i ≤ 2520 ∧ i ∣ 2520 := by decide
  have gain (c t u : ℕ) (hc : c ∣ H) (h71 : 71 ∣ c) (hw : (t * c) ^ 2 ≤ width T)
      (hu : u ^ 2 ≤ mass (v.filter (· ≤ t))) : (u * c) ^ 2 ≤ width T := by
    have hc0 := Nat.pos_of_dvd_of_pos hc hH
    have hcH := Nat.le_of_dvd hH hc
    have hsub : ((v.filter (· ≤ t)).image (· * c)) ⊆ T \ S := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hkv, hkt⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, hbound, hd⟩ := hv k hkv
      have hD : k * c ∈ D := by
        refine dmem.mpr ⟨mul_dvd_mul hd hc, ?_, ?_⟩
        · calc
            2 ≤ k := hk2
            _ = k * 1 := (Nat.mul_one k).symm
            _ ≤ k * c := Nat.mul_le_mul_left k (show 1 ≤ c from hc0)
        · calc
            2 * (k * c) = (2 * k) * c := (Nat.mul_assoc 2 k c).symm
            _ ≤ 2520 * H := Nat.mul_le_mul hbound hcH
      have hW : (k * c) ^ 2 ≤ width T := by
        calc
          (k * c) ^ 2 ≤ (t * c) ^ 2 := by gcongr <;> exact hkt
          _ ≤ width T := hw
      refine Finset.mem_sdiff.mpr ⟨closed hD hW, ?_⟩
      intro hi
      exact (bmem.mp (show k * c ∈ B J from hi)).2.2 (h71.trans ⟨k, Nat.mul_comm _ _⟩)
    have hle := mono hsub
    rw [scale _ _ hc0] at hle
    have := Nat.mul_le_mul_right (c ^ 2) hu
    dsimp only [width]
    rw [mul_pow]
    omega
  have d1 : 630 ^ 2 ≤ mass (v.filter (· ≤ 315)) := by decide
  have grow (j : ℕ) (hj : j ≤ K) : (315 * (R * 2 ^ j)) ^ 2 ≤ width T := by
    induction j with
    | zero =>
      simp only [pow_zero, mul_one]
      change J ≤ (4 ^ J - 1) + mass (T \ S)
      have := powLarge J
      omega
    | succ j ih =>
      have hj' : j ≤ K := by omega
      have h := gain _ 315 630 (layer hj') (primeLayer j) (ih hj') d1
      rwa [show 315 * (R * 2 ^ (j + 1)) = 630 * (R * 2 ^ j) by rw [pow_succ]; ring]
  have h630 := gain H 315 630 (dvd_refl _) (primeLayer K) (grow K le_rfl) d1
  have h840 := gain H 630 840 (dvd_refl _) (primeLayer K) h630 (by decide)
  have h1260 := gain H 840 1260 (dvd_refl _) (primeLayer K) h840 (by decide)
  let q (i : ℕ) := (N / i) ^ 2
  let g (i : ℕ) := f (q i)
  have target (n : ℕ) (hn : 2 ≤ n) (hd : n ∣ R) :
      ∃ i ∈ T, q i = n ^ 2 ∧ mass S + 1 ≤ i ^ 2 := by
    obtain ⟨r, hr'⟩ := hd
    let i := (2520 * r) * 2 ^ K
    have he : N = n * i := by dsimp only [N, H, i]; rw [hr']; ring
    have hr0 : 0 < r := by
      by_contra! h
      have : r = 0 := by omega
      simp [this] at hr'
      omega
    have hbig : 2520 * 2 ^ K ≤ i :=
      Nat.mul_le_mul_right _ (by omega : 2520 ≤ 2520 * r)
    have h2 : 0 < 2 ^ K := by positivity
    have hi : 0 < i := by omega
    have hsmall : 2 * i ≤ N := he ▸ Nat.mul_le_mul_right i hn
    have hle : i ≤ 1260 * H := by change 2 * i ≤ 2520 * H at hsmall; omega
    refine ⟨i, closed (dmem.mpr ⟨⟨n, he.trans (Nat.mul_comm _ _)⟩, by omega, hsmall⟩)
      ((Nat.pow_le_pow_left hle 2).trans h1260), ?_, ?_⟩
    · simp [q, he, hi]
    · have hk : mass S < K := by dsimp [K]; omega
      calc
        mass S + 1 ≤ 4 ^ K := by have := powLarge K; omega
        _ = (2 ^ K) ^ 2 := (mul_pow (2 : ℕ) 2 K).trans (pow_two (2 ^ K : ℕ)).symm
        _ ≤ i ^ 2 := Nat.pow_le_pow_left (by omega) 2
  let neg := T.filter (fun i => g i = -1)
  have hnT : neg ⊆ T := Finset.filter_subset _ _
  have single {i : ℕ} {t : Finset ℕ} (hi : i ∈ t) : i ^ 2 ≤ mass t :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (j ^ 2)) hi
  have hQ : mass S + 1 ≤ mass neg := by
    obtain ⟨i, hi, he, hw⟩ := target b hb ⟨Nat.factorial 71 * a, by dsimp [R]; ring⟩
    exact hw.trans (single (Finset.mem_filter.mpr ⟨hi, by simpa [g, he] using hfb⟩ :
      i ∈ neg))
  have hP : mass S + 1 ≤ mass (T \ neg) := by
    obtain ⟨i, hi, he, hw⟩ := target a ha ⟨Nat.factorial 71 * b, by dsimp [R]; ring⟩
    have hg : g i = 1 := by simpa [g, he] using hfa
    exact hw.trans (single (show i ∈ T \ neg by norm_num [neg, hi, hg]))
  have ht₁ : mass (T \ neg) + mass neg = mass T := Finset.sum_sdiff hnT
  have ht₂ : mass (T \ S) + mass S = mass T := Finset.sum_sdiff hST
  obtain ⟨u, hu, heu⟩ := hl 0 (Nat.zero_le _)
  have hlS : l ≤ mass S := by simpa [heu] using (mono hu : mass u ≤ mass S)
  let m := if g 1 = 1 then mass neg - 1 else mass neg + 1
  have hm' : l ≤ m ∧ m ≤ l + width T := by
    dsimp only [m, width]
    split <;> omega
  obtain ⟨U, hUT, heU⟩ := hcov (m - l) (by omega)
  have hUm : mass U = m := by omega
  let V := T.filter (fun i => if i ∈ U then g i = 1 else g i = -1)
  have weights (s : Finset ℕ) (hs : s ⊆ T) :
      (mass s : ℝ) = ∑ i ∈ T, if i ∈ s then (i : ℝ) ^ 2 else 0 := by
    have h : T.filter (fun i => i ∈ s) = s := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨hs hi, hi⟩⟩
    rw [← Finset.sum_filter, h]
    simp [mass]
  have hV : ∑ i ∈ V, g i * (i : ℝ) ^ 2 = (mass U : ℝ) - (mass neg : ℝ) := by
    rw [weights U hUT, weights neg hnT, ← Finset.sum_sub_distrib]
    dsimp only [V]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    rcases (show g i = 1 ∨ g i = -1 from sign _) with h | h <;>
      by_cases hx : i ∈ U <;> norm_num [neg, hi, hx, h]
  let I := insert 1 V
  have hzero : ∑ i ∈ I, g i * (i : ℝ) ^ 2 = 0 := by
    have h1 : 1 ∉ V := by
      intro h
      have := (dmem.mp (hTD (Finset.mem_filter.mp h).1)).2.1
      omega
    have hQ' : 1 ≤ mass neg := by omega
    dsimp only [I]
    rw [Finset.sum_insert h1, hV, hUm]
    rcases (show g 1 = 1 ∨ g 1 = -1 from sign _) with h | h <;>
      norm_num [m, h, Nat.cast_sub hQ'] <;> ring
  have valid {i : ℕ} (hi : i ∈ I) : i ∣ N ∧ 0 < i ∧ 2 * i ≤ N := by
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact ⟨one_dvd _, by decide, by dsimp [N]; omega⟩
    · obtain ⟨hd, h2, hn⟩ := dmem.mp (hTD (Finset.mem_filter.mp h).1)
      exact ⟨hd, by omega, hn⟩
  have prod {i : ℕ} (hi : i ∈ I) : N / i * i = N := Nat.div_mul_cancel (valid hi).1
  have quo {i : ℕ} (hi : i ∈ I) : 2 ≤ N / i :=
    (Nat.le_div_iff_mul_le (valid hi).2.1).mpr (valid hi).2.2
  refine ⟨I.image q, ⟨q 1, Finset.mem_image.mpr ⟨1, Finset.mem_insert_self .., rfl⟩⟩, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    have := Nat.pow_le_pow_left (quo hi) 2
    change (IsSquare ((N / i) ^ 2) ∧ (N / i) ^ 2 ≠ 1) ∧ (N / i) ^ 2 ≠ 0
    exact ⟨⟨⟨N / i, by simp [pow_two]⟩, by omega⟩, by omega⟩
  · rw [Finset.sum_image]
    · calc
        _ = ∑ i ∈ I, (g i * (i : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          have he : ((N / i : ℕ) : ℝ) * (i : ℝ) = (N : ℝ) := by exact_mod_cast prod hi
          have hz : ((N / i : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (by have := quo hi; omega : N / i ≠ 0)
          have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast (valid hi).2.1.ne'
          change g i / (((N / i) ^ 2 : ℕ) : ℝ) = _
          rw [Nat.cast_pow, ← he]
          field_simp [hz, hi'] <;> ring
        _ = 0 := by rw [← Finset.sum_div, hzero, zero_div]
    · intro i hi j hj he
      have hij : N / i = N / j := Nat.pow_left_injective (by decide : 2 ≠ 0)
        (show (N / i) ^ 2 = (N / j) ^ 2 from he)
      have h := (prod hi).trans (prod hj).symm
      rw [hij] at h
      exact mul_left_cancel₀ (by have := quo hj; omega : N / j ≠ 0) h

end Erdos318
