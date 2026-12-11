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
# Erdős Problem 267

*Reference:* [erdosproblems.com/267](https://www.erdosproblems.com/267)
-/

@[expose] public section

namespace Erdos267

/--
The sum $\sum_n \frac 1 {F_{n}}$ itself was proved to be irrational by André-Jeannin.

Ref: André-Jeannin, Richard, _Irrationalité de la somme des inverses de certaines suites récurrentes_.
-/
theorem erdos_267.variants.fibonacci_inverse_sum :
    Irrational <| ∑' k, 1 / (Nat.fib k) := by
  classical
  rintro ⟨r, hr⟩
  let F (k : ℕ) : ℝ := Nat.fib k
  have fn (k : ℕ) : 0 ≤ F k := Nat.cast_nonneg _
  have fr (k : ℕ) : F (k + 2) = F k + F (k + 1) := by
    simp only [F, Nat.fib_add_two, Nat.cast_add] <;> ring
  have fp (k : ℕ) : 0 < F (k + 1) := by
    induction k with
    | zero => norm_num [F]
    | succ k h =>
      rw [fr k]
      exact add_pos_of_nonneg_of_pos (fn k) h
  have geom (k : ℕ) : 1 ≤ 2 * (2 / 3 : ℝ) ^ k * F (k + 1) := by
    induction k using Nat.twoStepInduction
    · norm_num [F]
    · norm_num [F, Nat.fib]
    · rename_i k h₀ h₁
      change 1 ≤ 2 * (2 / 3 : ℝ) ^ ((k + 1) + 1) * F ((k + 1) + 2)
      rw [fr (k + 1), pow_succ, pow_succ]
      rw [pow_succ] at h₁
      nlinarith only [h₀, h₁]
  have hs : Summable (fun k => 1 / F (k + 1)) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg zero_le_one (fn _))
      (fun k => (div_le_iff₀ (fp k)).2 (geom k))
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).mul_left 2)
  have hsum : (∑' k, 1 / F (k + 1)) = (r : ℝ) := by
    have h : Summable (fun k => 1 / F k) := (summable_nat_add_iff 1).1 hs
    simpa [F] using (h.sum_add_tsum_nat_add 1).trans hr.symm
  have hden : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hnum : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def, mul_comm (r.den : ℝ), div_mul_cancel₀ _ hden.ne']
  let D (n : ℕ) := ∏ i ∈ Finset.range n, Nat.fib (i + 1)
  let d (n : ℕ) : ℝ := D n
  have ds (n : ℕ) : d (n + 1) = d n * F (n + 1) := by
    simp only [d, D, F, Finset.prod_range_succ, Nat.cast_mul]
  have dp (n : ℕ) : 0 < d n := by
    induction n with
    | zero => simp [d, D]
    | succ n h =>
      rw [ds n]
      exact mul_pos h (fp n)
  let B (n k : ℕ) := ∏ i ∈ Finset.range n, F (i + 1) * F (k - i)
  let A (n p k : ℕ) :=
    (r.den : ℝ) * d (p + n) * B n k * d (k + p) / d (k + p + n + 1)
  have div_of_product {x y q : ℝ} (hq : q ≠ 0) (h : x = y * q) : x / q = y := by
    rw [h, mul_div_assoc, div_self hq, mul_one]
  have az (p k : ℕ) : A 0 p k = (r.den : ℝ) * d p / F (k + p + 1) := by
    simp only [A, B, Nat.add_zero, Finset.range_zero, Finset.prod_empty, mul_one, ds (k + p)]
    apply div_of_product (mul_ne_zero (dp (k + p)).ne' (fp (k + p)).ne')
    rw [mul_comm (d (k + p)) (F (k + p + 1)),
      ← mul_assoc _ (F (k + p + 1)) (d (k + p)), div_mul_cancel₀ _ (fp (k + p)).ne']
  have step (n p k : ℕ) : A (n + 1) p k =
      A n p k * F (p + n + 1) * (F (n + 1) * F (k - n)) / F (k + p + n + 2) := by
    unfold A
    rw [show B (n + 1) k = B n k * (F (n + 1) * F (k - n)) from Finset.prod_range_succ _ _,
      ← Nat.add_assoc p n 1, ← Nat.add_assoc (k + p) n 1,
      show k + p + n + 2 = (k + p + n + 1) + 1 by rfl,
      ds (p + n), ds (k + p + n + 1)]
    field_simp [(dp (k + p + n + 1)).ne', (fp (k + p + n + 1)).ne'] <;> ring
  have shift (n p k : ℕ) : A n (p + 1) k =
      A n p k * F (p + n + 1) * F (k + p + 1) / F (k + p + n + 2) := by
    unfold A
    rw [show p + 1 + n = p + n + 1 by omega,
      show k + (p + 1) + n + 1 = (k + p + n + 1) + 1 by omega,
      ← Nat.add_assoc k p 1,
      show k + p + n + 2 = (k + p + n + 1) + 1 by rfl,
      ds (p + n), ds (k + p), ds (k + p + n + 1)]
    field_simp [(dp (k + p + n + 1)).ne', (fp (k + p + n + 1)).ne'] <;> ring
  have prefixInt (p : ℕ) :
      ∃ z : ℤ, d p * (∑ k ∈ Finset.range p, 1 / F (k + 1)) = (z : ℝ) := by
    induction p with
    | zero => exact ⟨0, by simp⟩
    | succ p ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨(Nat.fib (p + 1) : ℤ) * z + D p, ?_⟩
      rw [ds p, Finset.sum_range_succ]
      push_cast
      change d p * F (p + 1) *
          ((∑ k ∈ Finset.range p, 1 / F (k + 1)) + 1 / F (p + 1)) =
        F (p + 1) * (z : ℝ) + d p
      rw [← hz, mul_add, mul_assoc (d p) (F (p + 1)) (1 / F (p + 1)),
        mul_comm (F (p + 1)) (1 / F (p + 1)), div_mul_cancel₀ _ (fp p).ne',
        mul_one, mul_comm (d p) (F (p + 1)), mul_assoc (F (p + 1)) (d p)]
  have baseSum (p : ℕ) : ∃ z : ℤ, HasSum (A 0 p) (z : ℝ) := by
    obtain ⟨v, hv⟩ := prefixInt p
    have ht : (∑ k ∈ Finset.range p, 1 / F (k + 1)) +
        (∑' k, 1 / F (k + p + 1)) = (r : ℝ) := by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (hs.sum_add_tsum_nat_add p).trans hsum
    have hu : Summable (fun k => 1 / F (k + p + 1)) := (summable_nat_add_iff p).2 hs
    have he : d p * (r.num : ℝ) - (r.den : ℝ) * (v : ℝ) =
        (r.den : ℝ) * d p * (∑' k, 1 / F (k + p + 1)) := by
      rw [← hnum, ← hv, ← ht, mul_left_comm (d p) (r.den : ℝ),
        mul_add (d p), mul_add (r.den : ℝ), add_sub_cancel_left,
        mul_assoc (r.den : ℝ) (d p)]
    have ha : A 0 p = (fun k => (r.den : ℝ) * d p * (1 / F (k + p + 1))) := by
      funext k
      simp only [az, div_eq_mul_inv, one_mul]
    refine ⟨(D p : ℤ) * r.num - (r.den : ℤ) * v, ?_⟩
    push_cast
    change HasSum (A 0 p) (d p * (r.num : ℝ) - (r.den : ℝ) * (v : ℝ))
    rw [he, ha]
    exact hu.hasSum.mul_left ((r.den : ℝ) * d p)
  have fa (m : ℕ) : ∀ x : ℕ, F (x + m + 1) = F m * F x + F (m + 1) * F (x + 1) := by
    induction m with
    | zero => simp [F]
    | succ m ih =>
      intro x
      rw [show x + m.succ + 1 = (x + 1) + m + 1 by omega, ih (x + 1)]
      change F m * F (x + 1) + F (m + 1) * F (x + 2) =
        F (m + 1) * F x + F (m + 2) * F (x + 1)
      rw [fr x, fr m]
      ring
  have backCoeffs (a : ℕ) : ∃ u v : ℤ, ∀ t : ℕ,
      F t = (u : ℝ) * F (t + a) + (v : ℝ) * F (t + a + 1) := by
    induction a with
    | zero => exact ⟨1, 0, by simp⟩
    | succ a ih =>
      obtain ⟨u, v, h⟩ := ih
      refine ⟨v - u, u, fun t => ?_⟩
      push_cast
      change F t = ((v : ℝ) - (u : ℝ)) * F (t + a + 1) + (u : ℝ) * F ((t + a) + 2)
      rw [fr (t + a)]
      linear_combination h t
  have coeff (a m : ℕ) : ∃ u v : ℤ, ∀ t : ℕ, F (m + 1) * F t =
      (u : ℝ) * F (t + a + m + 1) + (v : ℝ) * F (t + a) := by
    obtain ⟨u, v, h⟩ := backCoeffs a
    refine ⟨v, (Nat.fib (m + 1) : ℤ) * u - (Nat.fib m : ℤ) * v, fun t => ?_⟩
    push_cast
    change F (m + 1) * F t = (v : ℝ) * F (t + a + m + 1) +
      (F (m + 1) * (u : ℝ) - F m * (v : ℝ)) * F (t + a)
    rw [fa m (t + a)]
    linear_combination F (m + 1) * h t
  have sums (n : ℕ) : ∀ p : ℕ, ∃ z : ℤ, HasSum (A n p) (z : ℝ) := by
    induction n with
    | zero => exact baseSum
    | succ n ih =>
      intro p
      obtain ⟨u, v, h⟩ := coeff (n + p + 1) n
      obtain ⟨x, hx⟩ := ih p
      obtain ⟨y, hy⟩ := ih (p + 1)
      have he (k : ℕ) : A (n + 1) p k =
          ((u : ℝ) * F (p + n + 1)) * A n p k + (v : ℝ) * A n (p + 1) k := by
        rw [step n p k, shift n p k]
        by_cases hk : n ≤ k
        · have ht := h (k - n)
          rw [show k - n + (n + p + 1) = k + p + 1 by omega,
            show k + p + 1 + n + 1 = k + p + n + 2 by omega] at ht
          rw [ht]
          have hf : F (k + p + n + 2) ≠ 0 := (fp (k + p + n + 1)).ne'
          apply div_of_product hf
          rw [add_mul, mul_assoc (v : ℝ) _ (F (k + p + n + 2)), div_mul_cancel₀ _ hf]
          ring
        · have hb : B n k = 0 := by
            unfold B
            apply Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge hk))
            simp [F]
          have ha : A n p k = 0 := by simp [A, hb]
          simp [ha]
      refine ⟨(u * (Nat.fib (p + n + 1) : ℤ)) * x + v * y, ?_⟩
      push_cast
      change HasSum (A (n + 1) p)
        (((u : ℝ) * F (p + n + 1)) * (x : ℝ) + (v : ℝ) * (y : ℝ))
      rw [funext he]
      exact (hx.mul_left ((u : ℝ) * F (p + n + 1))).add (hy.mul_left (v : ℝ))
  have fle (i j : ℕ) : F i * F (j + 1) ≤ F (i + j) := by
    cases i with
    | zero => simpa [F] using fn j
    | succ i =>
      rw [show i.succ + j = j + i + 1 by omega, fa i j]
      change F (i + 1) * F (j + 1) ≤ F i * F j + F (i + 1) * F (j + 1)
      exact le_add_of_nonneg_left (mul_nonneg (fn i) (fn j))
  have hfactor (n k : ℕ) :
      2 * (F (n + 1) * (F (n + 1) * F (k - n))) ≤ F (k + n + 2) := by
    by_cases hk : n ≤ k
    · have h₂ : 2 * (F (n + 1) * F (n + 1)) ≤ F (n + 1 + (n + 1) + 1) := by
        rw [fa (n + 1) (n + 1)]
        change 2 * (F (n + 1) * F (n + 1)) ≤
          F (n + 1) * F (n + 1) + F (n + 2) * F (n + 2)
        have hle : F (n + 1) ≤ F (n + 2) := by
          rw [fr n]
          exact le_add_of_nonneg_left (fn n)
        rw [two_mul]
        exact add_le_add (le_refl _) (mul_le_mul hle hle (fn (n + 1)) (fn (n + 2)))
      have h := (mul_le_mul_of_nonneg_left h₂ (fn (k - n))).trans
        (fle (k - n) (n + 1 + (n + 1)))
      rw [show k - n + (n + 1 + (n + 1)) = k + n + 2 by omega,
        mul_comm (F (k - n)) (2 * (F (n + 1) * F (n + 1))),
        mul_assoc (2 : ℝ) (F (n + 1) * F (n + 1)) (F (k - n)),
        mul_assoc (F (n + 1)) (F (n + 1)) (F (k - n))] at h
      exact h
    · have hkn : k ≤ n := (lt_of_not_ge hk).le
      simpa [Nat.sub_eq_zero_of_le hkn, F] using fn (k + n + 2)
  have an (n k : ℕ) : 0 ≤ A n 0 k := by
    have hb : 0 ≤ B n k := by
      unfold B
      exact Finset.prod_nonneg fun i _ => mul_nonneg (fn (i + 1)) (fn (k - i))
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hden.le (dp _).le) hb) (dp _).le) (dp _).le
  have ap (n : ℕ) : 0 < A n 0 n := by
    have hb : 0 < B n n := by
      unfold B
      apply Finset.prod_pos
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      rw [show n - i = n - i - 1 + 1 by omega]
      exact mul_pos (fp i) (fp (n - i - 1))
    exact div_pos (mul_pos (mul_pos (mul_pos hden (dp _)) hb) (dp _)) (dp _)
  have hdec (n k : ℕ) : 2 * A (n + 1) 0 k ≤ A n 0 k := by
    rw [step n 0 k, ← mul_div_assoc]
    simp only [Nat.zero_add, Nat.add_zero]
    apply (div_le_iff₀ (show 0 < F (k + n + 2) from fp (k + n + 1))).2
    rw [mul_assoc (A n 0 k) (F (n + 1)) (F (n + 1) * F (k - n)),
      mul_left_comm (2 : ℝ) (A n 0 k)]
    exact mul_le_mul_of_nonneg_left (hfactor n k) (an n k)
  choose z hz using (fun n : ℕ => sums n 0)
  have zp (n : ℕ) : 0 < z n := by
    have h : A n 0 n ≤ ∑' k, A n 0 k := by
      apply (hz n).summable.le_tsum
      intros
      apply an
    rw [(hz n).tsum_eq] at h
    exact_mod_cast (ap n).trans_le h
  have zd (n : ℕ) : 2 * z (n + 1) ≤ z n := by
    have hs₂ := (hz (n + 1)).mul_left (2 : ℝ)
    have h := hs₂.summable.tsum_le_tsum (hdec n) (hz n).summable
    rw [hs₂.tsum_eq, (hz n).tsum_eq] at h
    exact_mod_cast h
  have hdown (n : ℕ) : z n + (n : ℤ) ≤ z 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := zd n
      have h' := zp (n + 1)
      change z (n + 1) + ((n + 1 : ℕ) : ℤ) ≤ z 0
      push_cast
      omega
  obtain ⟨m, hm⟩ := exists_nat_gt (z 0)
  exact (not_lt_of_ge ((le_add_of_nonneg_left (zp m).le).trans (hdown m))) hm

end Erdos267
