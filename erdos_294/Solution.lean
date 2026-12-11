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
# Erdős Problem 294

*References:*
- [erdosproblems.com/294](https://www.erdosproblems.com/294)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [LiSa24] Liu, Y. and Sawhney, M., *On further questions regarding unit fractions*.
  [arXiv:2404.07113](https://arxiv.org/abs/2404.07113) (2024).
-/

@[expose] public section

open Filter

namespace Erdos294

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

/-- `HasUnitFractionSolution m N` says that $1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ for some
integers $m=n_1<\cdots<n_k\leq N$: the $n_i$ form a finite set `s` whose least element is `m`. -/

def HasUnitFractionSolution (m N : ℕ) : Prop :=
  ∃ s : Finset ℕ, m ∈ s ∧ (∀ n ∈ s, m ≤ n ∧ n ≤ N) ∧ ∑ n ∈ s, (1 : ℚ) / n = 1

/-- $t(N)$: the least positive integer $t$ such that there is no solution to
$1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ with $t=n_1<\cdots<n_k\leq N$. The set of candidates
contains $N+1$, so `sInf` is a true minimum. -/
noncomputable def t (N : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ HasUnitFractionSolution m N}

/-- For $N\geq 1$ the solution $1=\frac11$ shows that $t=1$ is not a candidate. -/
theorem hasUnitFractionSolution_one {N : ℕ} (hN : 1 ≤ N) : HasUnitFractionSolution 1 N :=
  ⟨{1}, by simp, by simpa using hN, by simp⟩

/-- The set defining $t(N)$ contains $N+1$, so $t(N)\leq N+1$. -/
theorem t_le_succ (N : ℕ) : t N ≤ N + 1 :=
  Nat.sInf_le ⟨Nat.succ_pos N, fun h => by
    obtain ⟨s, hs, hall, -⟩ := h
    have := (hall _ hs).2
    omega⟩

/--
Erdős and Graham [ErGr80, p. 35] could show that $t(N)\ll\frac{N}{\log N}$. They gave no proof;
one is in [LiSa24, Section 4].
-/
theorem erdos_294.variants.erdos_graham_upper :
    (fun N : ℕ => (t N : ℝ)) ≪ (fun N : ℕ => (N : ℝ) / Real.log N) := by
  classical
  have row (n : ℕ) : ∃ d : ℕ, 0 < d ∧ d ≤ 4 ^ n ∧ ∀ i ≤ n, n.choose i ∣ d := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        exact ⟨1, by decide, by decide, by simp⟩
      obtain ⟨d, hd, hd', hdiv⟩ := ih (n / 2) (by omega)
      have hm : n / 2 ≤ n := by omega
      have hc : n.choose (n / 2) ≤ 2 ^ n := by
        rw [← Nat.sum_range_choose]
        exact Finset.single_le_sum (fun i _ => Nat.zero_le (n.choose i))
          (Finset.mem_range.mpr (by omega))
      refine ⟨n.choose (n / 2) * d, Nat.mul_pos (Nat.choose_pos hm) hd, ?_, ?_⟩
      · calc
          _ ≤ 2 ^ n * 4 ^ (n / 2) := Nat.mul_le_mul hc hd'
          _ ≤ 2 ^ n * 2 ^ n := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
            gcongr <;> omega
          _ = 4 ^ n := by rw [← mul_pow] <;> norm_num
      · have small (i : ℕ) (hi : i ≤ n / 2) : n.choose i ∣ n.choose (n / 2) * d := by
          refine dvd_trans ?_ (mul_dvd_mul (dvd_refl (n.choose (n / 2))) (hdiv i hi))
          refine ⟨(n - i).choose (n / 2 - i), ?_⟩
          apply Nat.choose_mul <;> omega
        intro i hi
        by_cases h : i ≤ n / 2
        · exact small i h
        · simpa only [Nat.choose_symm hi] using small (n - i) (by omega)
  refine Asymptotics.IsBigO.of_bound (2 * Real.log 32) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  let k := Nat.log 32 N
  have low : 32 ^ k ≤ N := by apply Nat.pow_log_le_self <;> omega
  have high : N < 32 ^ (k + 1) := by apply Nat.lt_pow_succ_log_self <;> omega
  obtain ⟨d, hd, hd', hrow⟩ := row k
  let D := (k + 1) * d
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos k) hd
  have divides (j : ℕ) (hj : 0 < j) (hj' : j ≤ k + 1) : j ∣ D := by
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨c, hc⟩ := hrow j (by omega)
      have e : (k + 1).choose (j + 1) * (j + 1).choose 1 =
          (k + 1).choose 1 * (k + 1 - 1).choose (j + 1 - 1) := by
        apply Nat.choose_mul <;> omega
      have he : (k + 1) * k.choose j = (j + 1) * (k + 1).choose (j + 1) := by
        simpa [Nat.mul_comm] using e.symm
      refine ⟨(k + 1).choose (j + 1) * c, ?_⟩
      dsimp only [D]
      rw [hc, ← mul_assoc, he, mul_assoc]
  have scale : (k + 1) * D ≤ N / (k + 1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2
    have h₂ : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    calc
      _ = (k + 1) * (k + 1) * (k + 1) * d := by
        change ((k + 1) * ((k + 1) * d)) * (k + 1) =
          (k + 1) * (k + 1) * (k + 1) * d
        ac_rfl
      _ ≤ 2 ^ k * 2 ^ k * 2 ^ k * 4 ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₂ h₂) h₂) hd'
      _ = 32 ^ k := by rw [← mul_pow, ← mul_pow, ← mul_pow] <;> norm_num
      _ ≤ N := low
  have hq := (Nat.mul_pos (Nat.succ_pos k) hD).trans_le scale
  obtain ⟨p, hp, hp₁, hp₂⟩ :
      ∃ p : ℕ, p.Prime ∧ N / (k + 1) < p ∧ p ≤ 2 * (N / (k + 1)) := by
    apply Nat.exists_prime_lt_and_le_two_mul <;> omega
  have hNp := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp hp₁
  have ht : t N ≤ p := by
    apply Nat.sInf_le
    refine ⟨hp.pos, ?_⟩
    rintro ⟨s, hs, hall, hsum⟩
    let u := s.filter fun n => p ∣ n
    let v := s.filter fun n => ¬ p ∣ n
    let w := fun n : ℕ => D / (n / p)
    let S := ∑ n ∈ u, w n
    have he (n : ℕ) (hn : n ∈ u) : n / p * p = n :=
      Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    have bounds (n : ℕ) (hn : n ∈ u) : 1 ≤ n / p ∧ n / p ≤ k + 1 := by
      obtain ⟨hmin, hmax⟩ := hall n (Finset.mem_filter.mp hn).1
      refine ⟨(Nat.le_div_iff_mul_le hp.pos).2 (by simpa using hmin), le_of_lt ?_⟩
      apply (Nat.div_lt_iff_lt_mul hp.pos).2
      exact hmax.trans_lt (by simpa only [mul_comm] using hNp)
    have hS : 0 < S := by
      have hpu : p ∈ u := Finset.mem_filter.mpr ⟨hs, dvd_refl p⟩
      have hw : 0 < w p := by simpa [w, Nat.div_self hp.pos] using hD
      exact hw.trans_le (Finset.single_le_sum (fun n _ => Nat.zero_le (w n)) hpu)
    have hSp : S < p := by
      have hsub : u ⊆ (Finset.Icc 1 (k + 1)).image (· * p) := by
        intro n hn
        exact Finset.mem_image.mpr ⟨n / p, Finset.mem_Icc.mpr (bounds n hn), he n hn⟩
      have hc : u.card ≤ k + 1 := calc
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (k + 1)).card := by apply Finset.card_image_le
        _ = _ := by simp [Nat.card_Icc]
      calc
        S ≤ ∑ _n ∈ u, D := Finset.sum_le_sum fun n _ => Nat.div_le_self D (n / p)
        _ = u.card * D := by simp
        _ ≤ (k + 1) * D := Nat.mul_le_mul_right D hc
        _ < p := scale.trans_lt hp₁
    have hu : (∑ n ∈ u, (1 : ℚ) / n) * ((p : ℚ) * D) = (S : ℚ) := by
      dsimp only [S]
      rw [Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl ?_
      intro n hn
      have h : w n * (n / p) = D :=
        Nat.div_mul_cancel (divides _ (bounds n hn).1 (bounds n hn).2)
      have hw : w n * n = p * D := calc
        _ = w n * (n / p * p) := congrArg (w n * ·) (he n hn).symm
        _ = _ := by rw [← mul_assoc, h, mul_comm]
      have hn₀ : (n : ℚ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (hp.pos.trans_le (hall n (Finset.mem_filter.mp hn).1).1))
      have hr : (w n : ℚ) * n = (p : ℚ) * D := by exact_mod_cast hw
      rw [← hr]
      field_simp [hn₀] <;> ring
    have rep (z : Finset ℕ) (hz : ∀ n ∈ z, ¬ p ∣ n) :
        ∃ a b : ℕ, (¬ p ∣ b) ∧ (∑ n ∈ z, (1 : ℚ) / n) * b = a := by
      induction z using Finset.induction_on with
      | empty =>
        exact ⟨0, 1, fun h => (not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide) h), by simp⟩
      | @insert n z hn ih =>
        have hnp := hz n (by simp)
        obtain ⟨a, b, hb, hab⟩ := ih (fun i hi => hz i (by simp [hi]))
        refine ⟨b + a * n, n * b, fun h => (hp.dvd_mul.mp h).elim hnp hb, ?_⟩
        have hn₀ : (n : ℚ) ≠ 0 := by
          exact_mod_cast (show n ≠ 0 from fun e => hnp (by simp [e]))
        rw [Finset.sum_insert hn]
        push_cast
        rw [← hab]
        field_simp [hn₀] <;> ring
    obtain ⟨a, b, hb, hab⟩ := rep v (fun n hn => (Finset.mem_filter.mp hn).2)
    have hsplit : (∑ n ∈ u, (1 : ℚ) / n) + (∑ n ∈ v, (1 : ℚ) / n) = 1 := calc
      _ = ∑ n ∈ s, (1 : ℚ) / n := by apply Finset.sum_filter_add_sum_filter_not
      _ = _ := hsum
    have e : (S : ℚ) * b + (a : ℚ) * ((p : ℚ) * D) = (p : ℚ) * D * b := by
      linear_combination ((p : ℚ) * D * b) * hsplit - (b : ℚ) * hu - ((p : ℚ) * D) * hab
    have en : S * b + a * (p * D) = p * D * b := by exact_mod_cast e
    have hdiv : p ∣ S * b := by
      have h : p ∣ p * D * b - a * (p * D) :=
        Nat.dvd_sub ⟨D * b, by ac_rfl⟩ ⟨a * D, by ac_rfl⟩
      simpa [← en] using h
    exact (not_le_of_gt hSp) (Nat.le_of_dvd hS ((hp.dvd_mul.mp hdiv).resolve_right hb))
  have hmul : t N * (k + 1) ≤ 2 * N := calc
    _ ≤ (2 * (N / (k + 1))) * (k + 1) := Nat.mul_le_mul_right _ (ht.trans hp₂)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hmul' : (t N : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hmul
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hn
  have hl : Real.log N ≤ ((k + 1 : ℕ) : ℝ) * Real.log 32 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (zero_lt_one.trans hn) (by exact_mod_cast high.le)
  change ‖(t N : ℝ)‖ ≤ 2 * Real.log 32 * ‖(N : ℝ) / Real.log N‖
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (t N) : (0 : ℝ) ≤ t N),
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hlog.le)]
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (t N) : (0 : ℝ) ≤ t N),
    mul_le_mul_of_nonneg_right hmul' (Real.log_pos (by norm_num : (1 : ℝ) < 32)).le]

end Erdos294
