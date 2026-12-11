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
# Erdős Problem 18

*Reference:*
* [erdosproblems.com/18](https://www.erdosproblems.com/18)
* [ErGr80] Erdős, P. and Graham, R. L. (1980). Old and New Problems and Results in Combinatorial Number
Theory. Monographies de L'Enseignement Mathématique, 28. Université de Genève. (See the
sections on Egyptian fractions or practical numbers).
* [Vo85] Vose, Michael D., Egyptian fractions. Bull. London Math. Soc. (1985), 21-24.
-/

@[expose] public section


/-- The set of subset sums of a set `A ⊆ M`. -/
def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

/-- If `A ⊆ B`, then `subsetSums A ⊆ subsetSums B`. -/
@[gcongr]
theorem subsetSums_mono {M : Type*} [AddCommMonoid M] {A B : Set M} (h : A ⊆ B) :
    subsetSums A ⊆ subsetSums B :=
  fun _ ⟨C, hC⟩ => ⟨C, hC.1.trans h, hC.2⟩

namespace Nat

/-- A natural number $n$ is *practical* if every positive integer $m ≤ n$ can be represented
as a sum of distinct divisors of $n$. -/
def IsPractical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → m ∈ subsetSums n.divisors

end Nat

open Filter Asymptotics Real

namespace Erdos18

/-- For a practical number $n$, $h(n)$ is the maximum over all $1 ≤ m ≤ n$ of
the minimum number of divisors of $n$ needed to represent $m$ as a sum of
distinct divisors. -/

noncomputable def practicalH (n : ℕ) : ℕ :=
  Finset.sup (Finset.Icc 1 n) fun m =>
    sInf {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums D}

/- ### Examples for `practicalH` -/

/-- $h(1) = 1$: we need the single divisor {1} to represent 1. -/
theorem practicalH_one : practicalH 1 = 1 := by
  norm_num [subsetSums, practicalH]

/-- $h(2) = 1$: divisors are {1, 2}, each of m=1,2 needs only 1 divisor. -/
theorem practicalH_two : practicalH 2 = 1 := by
  simp only [practicalH, (by decide : Finset.Icc 1 2 = ({1, 2} : Finset ℕ)),
    (by decide : Nat.divisors 2 = ({1, 2} : Finset ℕ)), Finset.sup_insert, Finset.sup_singleton]
  have h1 : sInf {k | ∃ D : Finset ℕ, D ⊆ {1, 2} ∧ D.card = k ∧ 1 ∈ subsetSums D} = 1 :=
    le_antisymm (Nat.sInf_le ⟨{1}, by simp, rfl, {1}, rfl.subset, by simp⟩)
      (le_csInf ⟨1, {1}, by simp, rfl, {1}, rfl.subset, by simp⟩ fun k ⟨D, _, hD, B, hB, hm⟩ =>
        hD ▸ Finset.one_le_card.mpr ((Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hm).mono hB))
  have h2 : sInf {k | ∃ D : Finset ℕ, D ⊆ {1, 2} ∧ D.card = k ∧ 2 ∈ subsetSums D} = 1 :=
    le_antisymm (Nat.sInf_le ⟨{2}, by simp, rfl, {2}, rfl.subset, by simp⟩)
      (le_csInf ⟨1, {2}, by simp, rfl, {2}, rfl.subset, by simp⟩ fun k ⟨D, _, hD, B, hB, hm⟩ =>
        hD ▸ Finset.one_le_card.mpr ((Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hm).mono hB))
  simp [h1, h2]

/-- $h(6) = 2$: divisors are {1, 2, 3, 6}. The hardest m to represent is
m=4 or m=5, each requiring 2 divisors: 4=1+3, 5=2+3. -/
theorem practicalH_six : practicalH 6 = 2 := by
  have hdiv : Nat.divisors 6 = ({1, 2, 3, 6} : Finset ℕ) := by decide
  apply le_antisymm
  · -- practicalH 6 ≤ 2 : each m in [1,6] is a sum of at most two divisors of 6.
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hm1, hm2⟩ := hm
    interval_cases m
    · exact Nat.sInf_le ⟨{1, 2}, by rw [hdiv]; decide, by decide, {1}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2}, by rw [hdiv]; decide, by decide, {2}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2}, by rw [hdiv]; decide, by decide, {1, 2}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 3}, by rw [hdiv]; decide, by decide, {1, 3}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{2, 3}, by rw [hdiv]; decide, by decide, {2, 3}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 6}, by rw [hdiv]; decide, by decide, {6}, by simp, by decide⟩
  · -- 2 ≤ practicalH 6, witnessed by m = 4 (which needs two divisors: 4 = 1 + 3).
    have h4 : (4 : ℕ) ∈ Finset.Icc 1 6 := by decide
    refine le_trans ?_ (Finset.le_sup h4)
    apply le_csInf
    · exact ⟨2, {1, 3}, by rw [hdiv]; decide, by decide, {1, 3}, by simp, by decide⟩
    · rintro k ⟨D, hDsub, hDcard, B, hBsub, hBsum⟩
      by_contra! hk
      interval_cases k
      · -- D.card = 0 : D = ∅, so B = ∅ and the sum is 0 ≠ 4.
        rw [Finset.card_eq_zero] at hDcard
        subst hDcard
        rw [Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty] at hBsub
        subst hBsub
        simp at hBsum
      · -- D.card = 1 : D = {d} with d ∣ 6, so the sum is 0 or d, neither equal to 4.
        rw [Finset.card_eq_one] at hDcard
        obtain ⟨d, rfl⟩ := hDcard
        have hd : d ∈ Nat.divisors 6 := hDsub (by simp)
        rw [hdiv] at hd
        rw [Finset.coe_subset, Finset.subset_singleton_iff] at hBsub
        fin_cases hd <;>
          rcases hBsub with h | h <;> subst h <;> simp at hBsum

/-- $h(12) = 3$: divisors are {1, 2, 3, 4, 6, 12}. The hardest m is
m=11, requiring 3 divisors: 11=1+4+6. -/
theorem practicalH_twelve : practicalH 12 = 3 := by
  have hdiv : Nat.divisors 12 = ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by decide
  apply le_antisymm
  · -- practicalH 12 ≤ 3 : each m in [1,12] is a sum of at most three divisors of 12.
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hm1, hm2⟩ := hm
    interval_cases m
    · exact Nat.sInf_le ⟨{1, 2, 3}, by rw [hdiv]; decide, by decide, {1}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2, 3}, by rw [hdiv]; decide, by decide, {2}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2, 3}, by rw [hdiv]; decide, by decide, {3}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 4, 6}, by rw [hdiv]; decide, by decide, {4}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 4, 6}, by rw [hdiv]; decide, by decide, {1, 4}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2, 3}, by rw [hdiv]; decide, by decide, {1, 2, 3}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 4, 6}, by rw [hdiv]; decide, by decide, {1, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{2, 4, 6}, by rw [hdiv]; decide, by decide, {2, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{3, 4, 6}, by rw [hdiv]; decide, by decide, {3, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{4, 6, 12}, by rw [hdiv]; decide, by decide, {4, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 4, 6}, by rw [hdiv]; decide, by decide, {1, 4, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{2, 4, 6}, by rw [hdiv]; decide, by decide, {2, 4, 6}, by simp, by decide⟩
  · -- 3 ≤ practicalH 12, witnessed by m = 11 (needs three divisors: 11 = 1 + 4 + 6).
    have h11 : (11 : ℕ) ∈ Finset.Icc 1 12 := by decide
    refine le_trans ?_ (Finset.le_sup h11)
    apply le_csInf
    · exact ⟨3, {1, 4, 6}, by rw [hdiv]; decide, by decide, {1, 4, 6}, by simp, by decide⟩
    · rintro k ⟨D, hDsub, hDcard, B, hBsub, hBsum⟩
      by_contra! hk
      interval_cases k
      · rw [Finset.card_eq_zero] at hDcard
        subst hDcard
        rw [Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty] at hBsub
        subst hBsub
        simp at hBsum
      · rw [Finset.card_eq_one] at hDcard
        obtain ⟨d, rfl⟩ := hDcard
        have hd : d ∈ Nat.divisors 12 := hDsub (by simp)
        rw [hdiv] at hd
        rw [Finset.coe_subset, Finset.subset_singleton_iff] at hBsub
        fin_cases hd <;> rcases hBsub with h | h <;> subst h <;> simp at hBsum
      · rw [Finset.card_eq_two] at hDcard
        obtain ⟨a, b, hab, rfl⟩ := hDcard
        have ha : a ∈ Nat.divisors 12 := hDsub (by simp)
        have hb : b ∈ Nat.divisors 12 := hDsub (by simp)
        rw [hdiv] at ha hb
        have hBp : B ⊆ ({a, b} : Finset ℕ) := Finset.coe_subset.mp hBsub
        have key : ∀ S ∈ ({a, b} : Finset ℕ).powerset, S.sum (fun x => x) ≠ 11 := by
          fin_cases ha <;> fin_cases hb <;> decide
        exact key B (Finset.mem_powerset.mpr hBp) hBsum.symm

/-- For any practical number $n$, $h(n)$ ≤ number of divisors of $n$. -/
theorem practicalH_le_divisors (n : ℕ) (hn : Nat.IsPractical n) :
    practicalH n ≤ n.divisors.card := by
  simp only [practicalH, Finset.sup_le_iff, Finset.mem_Icc]
  exact fun m ⟨_, hm⟩ => Nat.sInf_le ⟨n.divisors, Finset.Subset.refl _, rfl, hn m hm⟩

/-- $h(n!)$ is well-defined since $n!$ is practical for $n ≥ 1$. -/
theorem factorial_isPractical (n : ℕ) : Nat.IsPractical n.factorial := by
    induction n with
  | zero =>
    intro m hm; simp at hm; interval_cases m
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ n ih =>
    intro m hm
    by_cases hle : m ≤ n.factorial
    · exact subsetSums_mono (by exact_mod_cast (Nat.divisors_subset_of_dvd
        (Nat.factorial_ne_zero _) (Nat.factorial_dvd_factorial n.le_succ))) (ih m hle)
    · push Not at hle; rw [Nat.factorial_succ] at hm
      set q := m / (n + 1); set r := m % (n + 1)
      have h_div : m = (n + 1) * q + r := (Nat.div_add_mod m (n + 1)).symm
      have h_r_lt : r < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
      obtain ⟨B, hB_sub, hB_sum⟩ := ih q (Nat.div_le_of_le_mul (by linarith))
      have hdvd : ∀ d ∈ B, d * (n + 1) ∈ (n + 1).factorial.divisors := fun d hd => by
        refine Nat.mem_divisors.mpr ⟨?_, Nat.factorial_ne_zero _⟩
        rw [mul_comm, Nat.factorial_succ]
        exact mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (by exact_mod_cast hB_sub hd))
      have hB'_sum : (B.image (· * (n + 1))).sum id = (n + 1) * q := by
        rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by omega) h)]
        simp [Finset.mul_sum, mul_comm, hB_sum]
      by_cases hr : r = 0
      · rw [show m = (B.image (· * (n + 1))).sum id from by rw [hB'_sum]; omega]
        exact ⟨_, fun x hx => by
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx; exact hdvd d hd, rfl⟩
      · have h_disj : Disjoint (B.image (· * (n + 1))) {r} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_image]; rintro ⟨d, hd, hdr⟩
          have : 0 < d := Nat.pos_of_dvd_of_pos
            (Nat.dvd_of_mem_divisors (by exact_mod_cast hB_sub hd)) (Nat.factorial_pos n)
          have := le_mul_of_one_le_left (Nat.zero_le (n + 1)) this
          omega
        rw [show m = (B.image (· * (n + 1)) ∪ {r}).sum id from by
          rw [Finset.sum_union h_disj, Finset.sum_singleton, hB'_sum, id_eq]; exact h_div]
        exact ⟨_, fun x hx => by
          rcases Finset.mem_union.mp hx with h | h
          · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h; exact hdvd d hd
          · rw [Finset.mem_singleton.mp h]; exact Nat.mem_divisors.mpr
              ⟨(Nat.dvd_factorial (by omega) (by omega)).trans
                (Nat.factorial_dvd_factorial n.le_succ), Nat.factorial_ne_zero _⟩, rfl⟩

/--
**Vose's Theorem.**
Vose proved the existence of infinitely many practical numbers $m$ such that
$h(m) \ll (\log m)^{1/2}$. This gives a positive answer to a weaker form of Conjecture 1.
-/
theorem erdos_18_vose :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ m in atTop, Nat.IsPractical m ∧
      (practicalH m : ℝ) < C * (log m) ^ (1 / 2 : ℝ) := by
  classical
  let a (k : ℕ) : ℕ := 4 * 2 ^ k
  let b (k : ℕ) : ℕ := 2 * 2 ^ k + 1
  let B : ℕ → ℕ := Nat.rec 1 (fun k z => a k * z)
  let N : ℕ → ℕ := Nat.rec 1 (fun k z => a k * b k * z)
  have nearDiv : ∀ k t m : ℕ, t * B k ≤ m → m < 2 * (t * B k) →
      ∃ e : ℕ, e ∣ N k ∧ t * e ≤ m ∧ m * 2 ^ k < t * e * (2 ^ k + 1) := by
    intro k
    induction k with
    | zero =>
      intro t m hl hu
      exact ⟨1, one_dvd _, by simpa [B] using hl, by simpa [B, mul_comm] using hu⟩
    | succ k ih =>
      intro t m hl hu
      change t * (a k * B k) ≤ m at hl
      change m < 2 * (t * (a k * B k)) at hu
      obtain ⟨e, he, hl', hu'⟩ := ih (t * a k) m
        (by simpa only [mul_assoc] using hl) (by simpa only [mul_assoc] using hu)
      have ha : a k ∣ a k * b k := ⟨b k, rfl⟩
      have hb : 2 * b k ∣ a k * b k := ⟨2 * 2 ^ k, by dsimp only [a]; ring⟩
      by_cases h : t * (2 * b k * e) ≤ m
      · refine ⟨2 * b k * e, mul_dvd_mul hb he, h, ?_⟩
        simp only [a, b, pow_succ] at hu' ⊢
        nlinarith only [hu', Nat.zero_le (t * e)]
      · refine ⟨a k * e, mul_dvd_mul ha he, by simpa only [mul_assoc] using hl', ?_⟩
        calc
          m * 2 ^ (k + 1) < (t * (2 * b k * e)) * 2 ^ (k + 1) :=
            mul_lt_mul_of_pos_right (lt_of_not_ge h) (by positivity)
          _ = t * (a k * e) * (2 ^ (k + 1) + 1) := by
            simp only [a, b, pow_succ]
            ring
  have dyadic (x : ℕ) : ∀ j m : ℕ, x ≤ m → m < 2 ^ j * (2 * x) →
      ∃ u : ℕ, u ∣ 2 ^ j ∧ u * x ≤ m ∧ m < 2 * (u * x) := by
    intro j
    induction j with
    | zero =>
      intro m hl hu
      exact ⟨1, one_dvd _, by simpa using hl, by simpa using hu⟩
    | succ j ih =>
      intro m hl hu
      by_cases h : 2 ^ (j + 1) * x ≤ m
      · exact ⟨2 ^ (j + 1), dvd_refl _, h,
          by simpa only [mul_left_comm, mul_assoc, mul_comm] using hu⟩
      · obtain ⟨u, hd, h₁, h₂⟩ := ih m hl
          (by simpa only [pow_succ, mul_assoc] using lt_of_not_ge h)
        exact ⟨u, hd.trans ⟨2, pow_succ _ _⟩, h₁, h₂⟩
  let R (n c m : ℕ) : Prop := ∃ D : Finset ℕ,
    (∀ d ∈ D, d ∣ n) ∧ D.sum id = m ∧ D.card ≤ c
  have weakenR {n c c' m : ℕ} (h : R n c m) (hle : c ≤ c') : R n c' m := by
    obtain ⟨D, hd, hs, hc⟩ := h
    exact ⟨D, hd, hs, hc.trans hle⟩
  have prependR {n c m d : ℕ} (hd : d ∣ n) (hl : d ≤ m) (hr : m - d < d)
      (h : R n c (m - d)) : R n (c + 1) m := by
    obtain ⟨D, hD, hs, hc⟩ := h
    have hn : d ∉ D := by
      intro ht
      have : d ≤ D.sum id :=
        Finset.single_le_sum (fun i (_ : i ∈ D) => Nat.zero_le (id i)) ht
      omega
    refine ⟨insert d D, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hd
      · exact hD i hi
    · rw [Finset.sum_insert hn, hs]
      change d + (m - d) = m
      omega
    · simpa [hn] using hc
  have extendR (k s n c : ℕ) (hn : s * a k * N k ∣ n)
      (g : ∀ m ≤ s * B k, R n c m) : ∀ m ≤ a k * (s * B k), R n (c + 3) m := by
    let x := s * B k
    have hp : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) k)
    have pickDiv (m : ℕ) (hx : x < m) (hm : m ≤ a k * x) :
        ∃ d : ℕ, d ∣ n ∧ d ≤ m ∧ m - d < d ∧ (m - d) * 2 ^ k < m := by
      have ha : (2 : ℕ) ^ (k + 2) = a k := by
        simp only [a, pow_add] <;> ring
      obtain ⟨u, hu, hlo, hhi⟩ := dyadic x (k + 2) m hx.le (by
        rw [ha, show a k * (2 * x) = 2 * (a k * x) by ring]
        omega)
      rw [ha] at hu
      obtain ⟨e, he, hl, hr⟩ := nearDiv k (u * s) m
        (by simpa only [x, mul_assoc] using hlo) (by simpa only [x, mul_assoc] using hhi)
      let d := u * s * e
      have hd : d ∣ s * a k * N k := by
        change u * s * e ∣ s * a k * N k
        rw [mul_comm u s]
        exact mul_dvd_mul (mul_dvd_mul (dvd_refl s) hu) he
      change d ≤ m at hl
      change m * 2 ^ k < d * (2 ^ k + 1) at hr
      have hgap : (m - d) * 2 ^ k < d := by
        rw [Nat.sub_mul]
        rw [mul_add, mul_one] at hr
        have := Nat.mul_le_mul_right (2 ^ k) hl
        omega
      have hle : m - d ≤ (m - d) * 2 ^ k := by
        simpa only [mul_one] using Nat.mul_le_mul_left (m - d) hp
      exact ⟨d, hd.trans hn, hl, hle.trans_lt hgap, hgap.trans_le hl⟩
    have hax : 4 * x ≤ a k * x := Nat.mul_le_mul_right x (by dsimp only [a]; omega)
    have twice (y q : ℕ) (hy : x ≤ y) (g' : ∀ i ≤ y, R n q i)
        (m : ℕ) (hm : m ≤ 2 * y) (hm' : m ≤ a k * x) : R n (q + 1) m := by
      by_cases h : m ≤ y
      · exact weakenR (g' m h) (by omega)
      · obtain ⟨d, hd, hl, hr, _⟩ := pickDiv m (by omega) hm'
        exact prependR hd hl hr (g' (m - d) (by omega))
    have g₂ (m : ℕ) (hm : m ≤ 2 * x) : R n (c + 1) m :=
      twice x c le_rfl g m hm (by omega)
    have g₄ (m : ℕ) (hm : m ≤ 4 * x) : R n (c + 2) m :=
      twice (2 * x) (c + 1) (by omega) g₂ m (by omega) (by omega)
    intro m hm
    change m ≤ a k * x at hm
    by_cases h : m ≤ 4 * x
    · exact weakenR (g₄ m h) (by omega)
    · obtain ⟨d, hd, hl, hr, hgap⟩ := pickDiv m (by omega) hm
      refine prependR hd hl hr (g₄ _ ?_)
      have ht : (m - d) * 2 ^ k < (4 * x) * 2 ^ k := by
        simpa only [a, mul_assoc, mul_left_comm, mul_comm] using hgap.trans_le hm
      by_contra! hbad
      exact (not_lt_of_ge (Nat.mul_le_mul_right (2 ^ k) hbad.le)) ht
  have low : ∀ k n : ℕ, N k ∣ n → ∀ m ≤ B k, R n (1 + 3 * k) m := by
    intro k
    induction k with
    | zero =>
      intro n _ m hm
      change m ≤ 1 at hm
      interval_cases m
      · exact ⟨∅, by simp, by simp, by simp⟩
      · exact ⟨{1}, by simp, by simp, by simp⟩
    | succ k ih =>
      intro n hn m hm
      have hd : a k * N k ∣ n := (show a k * N k ∣ N (k + 1) from
        ⟨b k, by change a k * b k * N k = a k * N k * b k; ring⟩).trans hn
      have hp : N k ∣ n := (show N k ∣ a k * N k from ⟨a k, mul_comm _ _⟩).trans hd
      have h := extendR k 1 n (1 + 3 * k) (by simpa only [one_mul] using hd)
        (by simpa only [one_mul] using ih n hp) m (by simpa only [one_mul] using hm)
      exact weakenR h (by omega)
  have high : ∀ k s n c : ℕ, s * N k ∣ n → (∀ m ≤ s * B k, R n c m) →
      ∀ m ≤ s * N k, R n (c + 3 * k) m := by
    intro k
    induction k with
    | zero =>
      intro s n c _ g m hm
      exact g m hm
    | succ k ih =>
      intro s n c hn g m hm
      change s * (a k * b k * N k) ∣ n at hn
      change m ≤ s * (a k * b k * N k) at hm
      have hd : s * b k * a k * N k ∣ n := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hn
      have hb : b k ≤ a k := by
        have : 0 < (2 : ℕ) ^ k := by positivity
        dsimp only [a, b]
        omega
      have g' (i : ℕ) (hi : i ≤ s * b k * B k) : R n c i := by
        apply g i
        change i ≤ s * (a k * B k)
        rw [← mul_assoc]
        exact hi.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s hb))
      have hmid := extendR k (s * b k) n c hd g'
      have h := ih (s * b k * a k) n (c + 3) hd
        (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hmid) m
        (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hm)
      exact weakenR h (by omega)
  have grow : ∀ k : ℕ, 2 ^ (k ^ 2) ≤ N k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change 2 ^ ((k + 1) ^ 2) ≤ (a k * b k) * N k
      rw [show (k + 1) ^ 2 = (k + k + 1) + k ^ 2 by ring, pow_add]
      refine Nat.mul_le_mul ?_ ih
      calc
        2 ^ (k + k + 1) = (2 * 2 ^ k) * 2 ^ k := by
          simp only [pow_add, pow_one]
          ring
        _ ≤ a k * b k := Nat.mul_le_mul (by dsimp only [a]; omega) (by dsimp only [b]; omega)
  have hpos : 0 < Real.sqrt (log 2) := Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  refine ⟨8 / Real.sqrt (log 2), div_pos (by norm_num) hpos, frequently_atTop.2 ?_⟩
  intro M
  let k := M + 1
  have hk : 1 ≤ k := by dsimp only [k]; omega
  have hn : N k ≠ 0 :=
    (lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ (k ^ 2)) (grow k)).ne'
  have cover (m : ℕ) (hm : m ≤ N k) : ∃ D : Finset ℕ,
      D ⊆ (N k).divisors ∧ D.card ≤ 6 * k + 1 ∧ m ∈ subsetSums D := by
    obtain ⟨D, hd, hs, hc⟩ := high k 1 (N k) (1 + 3 * k) (by simp)
      (by simpa only [one_mul] using low k (N k) (dvd_refl _)) m (by simpa using hm)
    refine ⟨D, ?_, by omega, D, ?_, hs.symm⟩
    · intro d h
      exact Nat.mem_divisors.mpr ⟨hd d h, hn⟩
    · intro d h
      exact h
  refine ⟨N k, ?_, ?_, ?_⟩
  · calc
      M ≤ k := Nat.le_succ M
      _ ≤ k ^ 2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left k hk
      _ ≤ 2 ^ (k ^ 2) := le_of_lt Nat.lt_two_pow_self
      _ ≤ _ := grow k
  · intro m hm
    obtain ⟨D, hd, _, hs⟩ := cover m hm
    exact subsetSums_mono (Finset.coe_subset.mpr hd) hs
  · have hH : practicalH (N k) ≤ 6 * k + 1 := by
      unfold practicalH
      apply Finset.sup_le
      intro m hm
      obtain ⟨D, hd, hc, hs⟩ := cover m (Finset.mem_Icc.mp hm).2
      refine le_trans ?_ hc
      apply Nat.sInf_le
      exact ⟨D, hd, rfl, hs⟩
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (k ^ 2))
      (show (2 : ℝ) ^ (k ^ 2) ≤ N k by exact_mod_cast grow k)
    rw [Real.log_pow, Nat.cast_pow] at hlog
    have hroot : (k : ℝ) * Real.sqrt (log 2) ≤ Real.sqrt (log (N k)) := by
      calc
        _ = Real.sqrt ((k : ℝ) ^ 2 * log 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)]
        _ ≤ _ := Real.sqrt_le_sqrt hlog
    rw [← Real.sqrt_eq_rpow]
    calc
      _ < 8 * (k : ℝ) := by
        have h₁ : (practicalH (N k) : ℝ) ≤ 6 * (k : ℝ) + 1 := by exact_mod_cast hH
        have h₂ : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith only [h₁, h₂]
      _ = (8 / Real.sqrt (log 2)) * ((k : ℝ) * Real.sqrt (log 2)) := by
        field_simp [hpos.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

end Erdos18
