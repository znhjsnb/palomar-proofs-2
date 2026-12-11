/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 znhjsnb.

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
# Erdos Problem 126: Erdos-Turan Bounds log n << f(n) << n / log n (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/126.lean`
-/

@[expose] public section

open Filter

namespace Erdos126

def IsMaximalAddFactorsCard (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)

/--
Erdős and Turán proved [ErTu34] in their first joint paper that
$$
  \log n \ll f(n) \ll \frac{n}{\log n}
$$

[ErTu34] Erdős, Paul and Turan, Paul, _On a Problem in the Elementary Theory of Numbers_. Amer. Math. Monthly (1934), 608-611.
-/
theorem erdos_126.variants.IsBigO
    (f : ℕ → ℕ)
    (hf : IsMaximalAddFactorsCard f) :
    ((fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ)) ∧
      (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => n / Real.log n := by
  classical
  let s : ℕ × ℕ → ℕ := fun ⟨a, b⟩ => a + b
  let P (A : Finset ℕ) := ∏ x ∈ A.offDiag, s x
  let q (p a : ℕ) := p ^ ((2 * a).factorization p + 1)
  let side (d a : ℕ) := decide ((a : ZMod d).val < (-(a : ZMod d)).val)
  have separate {d a b : ℕ} (hd : d ≠ 0) (hs : d ∣ a + b) (ha : ¬ d ∣ 2 * a) :
      side d a ≠ side d b := by
    let _ : NeZero d := ⟨hd⟩
    have h : (a : ZMod d) + b = 0 := by rwa [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    have hab : -(a : ZMod d) = b := by linear_combination -h
    have hba : -(b : ZMod d) = a := by rw [← hab, neg_neg]
    have hv : (a : ZMod d).val ≠ (b : ZMod d).val := by
      intro he
      have he' : (a : ZMod d) = b := by
        first
        | exact ZMod.val_injective _ he
        | exact ZMod.val_injective he
        | simpa using congrArg (fun k : ℕ => (k : ZMod d)) he
      apply ha
      rw [← ZMod.natCast_eq_zero_iff, two_mul, Nat.cast_add, he']
      simpa only [he'] using h
    dsimp only [side]
    rw [hab, hba]
    rcases lt_or_gt_of_ne hv with hlt | hlt <;>
      simp only [hlt, not_lt_of_ge hlt.le, decide_true, decide_false] <;> decide
  have bound (A : Finset ℕ) : A.card ≤ 2 ^ ((P A).primeFactors.card + 1) := by
    let S := (P A).primeFactors
    let C (a : ℕ) : Bool × (S → Bool) :=
      (decide (a = 0), fun p => side (q p.val a) a)
    have hP : P A ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      rintro ⟨a, b⟩ h
      have : a ≠ b := (Finset.mem_offDiag.mp h).2.2
      change a + b ≠ 0
      omega
    have diff {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hlt : a < b) : C a ≠ C b := by
      intro he
      by_cases hz : a = 0
      · have hbz : b ≠ 0 := by omega
        simpa [C, hz, hbz] using congrArg Prod.fst he
      have ha0 : 2 * a ≠ 0 := by omega
      have hb0 : 2 * b ≠ 0 := by omega
      have hs0 : a + b ≠ 0 := by omega
      have hnd : ¬ a + b ∣ 2 * a := by
        intro h
        have := Nat.le_of_dvd (by omega : 0 < 2 * a) h
        omega
      apply hnd
      apply (Nat.factorization_le_iff_dvd hs0 ha0).mp
      intro p
      by_contra! hgt
      have pp : p.Prime := by
        by_contra hn
        have hzero : (a + b).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_prime (a + b) hn
        omega
      have dv (m : ℕ) (hm : m ≠ 0) (k : ℕ) : p ^ k ∣ m ↔ k ≤ m.factorization p := by
        first | exact pp.pow_dvd_iff_le_factorization hm
      have hd : q p a ∣ a + b := (dv _ hs0 _).mpr hgt
      have hn : ¬ q p a ∣ 2 * a := fun h =>
        (Nat.not_succ_le_self _) ((dv _ ha0 _).mp h)
      have flip {d : ℕ} (h : d ∣ a + b) : d ∣ 2 * a ↔ d ∣ 2 * b := by
        have hh : d ∣ 2 * a + 2 * b := by
          rw [← mul_add]
          exact dvd_mul_of_dvd_right h _
        constructor <;> intro hx <;> simpa using Nat.dvd_sub hh hx
      have hv : (2 * a).factorization p = (2 * b).factorization p := by
        apply le_antisymm
        · exact (dv _ hb0 _).mp
            ((flip ((dv _ hs0 _).mpr hgt.le)).mp ((dv _ ha0 _).mpr le_rfl))
        · exact le_of_not_gt fun h => hn ((flip hd).mpr ((dv _ hb0 _).mpr h))
      have hp : p ∣ a + b := by
        simpa only [pow_one] using (dv _ hs0 1).mpr (by omega)
      have hm : (a, b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hlt.ne⟩
      have hpS : p ∈ S := Nat.mem_primeFactors.mpr
        ⟨pp, hp.trans (Finset.dvd_prod_of_mem s hm), hP⟩
      have hbit := congrFun (congrArg Prod.snd he) (⟨p, hpS⟩ : S)
      change side (q p a) a = side (q p b) b at hbit
      have hq : q p a = q p b := by simp only [q, hv]
      rw [← hq] at hbit
      exact separate (pow_ne_zero _ pp.ne_zero) hd hn hbit
    have hinj : Function.Injective (fun a : A => C a.val) := by
      intro a b h
      rcases lt_trichotomy a.val b.val with hl | he | hg
      · exact (diff a.property b.property hl h).elim
      · exact Subtype.ext he
      · exact (diff b.property a.property hg h.symm).elim
    simpa [S, Fintype.card_fun, pow_succ, Nat.mul_comm] using
      Fintype.card_le_of_injective (fun a : A => C a.val) hinj
  constructor
  · refine Asymptotics.IsBigO.of_bound (2 * Real.log 2) ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    obtain ⟨A, hA, he⟩ : ∃ A : Finset ℕ, A.card = n ∧ (P A).primeFactors.card = f n := by
      by_contra h
      have bad : f n + 1 ≤ f n := by
        apply (hf n).2
        intro B hB
        have hl : f n ≤ (P B).primeFactors.card := (hf n).1 B hB
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hl (fun e => h ⟨B, hB, e.symm⟩))
      omega
    have hx : n ≤ 2 ^ (f n + 1) := by simpa only [hA, he] using bound A
    have hf1 : 1 ≤ f n := by
      by_contra! h
      have hz : f n = 0 := by omega
      have : n ≤ 2 := by simpa [hz] using hx
      omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hf1' : (1 : ℝ) ≤ f n := by exact_mod_cast hf1
    have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one hn1)
      (show (n : ℝ) ≤ 2 ^ (f n + 1) by exact_mod_cast hx)
    rw [Real.log_pow] at hl
    push_cast at hl
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
      abs_of_nonneg (show 0 ≤ (f n : ℝ) by positivity)]
    nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hf1')
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · let T (n : ℕ) := (Finset.range (2 * n + 1)).filter Nat.Prime
    have upper (n : ℕ) : f n ≤ (T n).card := by
      have h : f n ≤ (P (Finset.range n)).primeFactors.card := (hf n).1 _ (Finset.card_range n)
      apply h.trans (Finset.card_le_card ?_)
      intro p hp
      obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      have pick (I : Finset (ℕ × ℕ)) :
          p ∣ (∏ x ∈ I, s x) → ∃ x ∈ I, p ∣ s x := by
        first
        | exact (pp.dvd_finsetProd_iff ..).mp
        | exact (pp.prime.dvd_finsetProd_iff ..).mp
        | induction I using Finset.induction_on with
          | empty =>
            intro h
            have := Nat.le_of_dvd Nat.zero_lt_one (show p ∣ 1 by simpa using h)
            have := pp.two_le
            omega
          | @insert x I hx ih =>
            rw [Finset.prod_insert hx]
            intro h
            rcases pp.dvd_mul.mp h with h | h
            · exact ⟨x, Finset.mem_insert_self _ _, h⟩
            · obtain ⟨y, hy, hd'⟩ := ih h
              exact ⟨y, by simp [hy], hd'⟩
      obtain ⟨⟨a, b⟩, hm, hab⟩ := pick (Finset.range n).offDiag hd
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hm
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      change p ∣ a + b at hab
      have := Nat.le_of_dvd (show 0 < a + b by omega) hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pp⟩
    refine Asymptotics.IsBigO.of_bound (4 + 4 * Real.log 4) ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    let L := (T n).filter (fun p => n ≤ p ^ 2)
    have hnext : n < (n.sqrt + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt n
    have hc : f n ≤ n.sqrt + 1 + L.card := by
      have hs : T n ⊆ Finset.range (n.sqrt + 1) ∪ L := by
        intro p hp
        by_cases h : n ≤ p ^ 2
        · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hp, h⟩))
        · apply Finset.mem_union.mpr ∘ Or.inl ∘ Finset.mem_range.mpr
          by_contra! h'
          have := Nat.pow_le_pow_left h' 2
          omega
      simpa only [Finset.card_range] using
        (upper n).trans ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
    have hprim : (∏ p ∈ T n, p) ≤ 4 ^ (2 * n) := by
      first
      | exact primorial_le_four_pow (2 * n)
      | exact primorial_le_4_pow (2 * n)
      | let primes (k : ℕ) := (Finset.range (k + 1)).filter Nat.Prime
        let prodPrimes (k : ℕ) := ∏ p ∈ primes k, p
        have chooseBound (a b : ℕ) : (a + 1).choose b ≤ 2 ^ a := by
          induction a generalizing b with
          | zero =>
            cases b with
            | zero => decide
            | succ b => cases b <;> simp [Nat.choose]
          | succ a ih =>
            cases b with
            | zero =>
              simpa using
                (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) (a + 1)))
            | succ b =>
              rw [Nat.choose_succ_succ, pow_succ, mul_two]
              exact Nat.add_le_add (ih _) (ih _)
        have prodDvd (B : Finset ℕ) (z : ℕ)
            (hs : ∀ p ∈ B, p.Prime ∧ p ∣ z) : (∏ p ∈ B, p) ∣ z := by
          induction B using Finset.induction_on generalizing z with
          | empty => simp
          | @insert p B hp ih =>
            obtain ⟨pp, v, he⟩ := hs p (Finset.mem_insert_self _ _)
            have hv : (∏ q ∈ B, q) ∣ v := by
              apply ih
              intro q hq
              obtain ⟨pq, hqz⟩ := hs q (Finset.mem_insert_of_mem hq)
              rw [he] at hqz
              refine ⟨pq, (pq.dvd_mul.mp hqz).resolve_left ?_⟩
              intro hd
              have heq : q = p := by
                first
                | exact (Nat.prime_dvd_prime_iff_eq pq pp).mp hd
                | exact ((Nat.dvd_prime pp).mp hd).resolve_left pq.ne_one
              exact hp (heq ▸ hq)
            obtain ⟨w, hw⟩ := hv
            exact ⟨w, by rw [Finset.prod_insert hp, he, hw, mul_assoc]⟩
        have step (x m : ℕ) (hm : m ≤ x) (hx : x - m ≤ m) :
            prodPrimes x ≤ prodPrimes m * x.choose m := by
          have hpos : 0 < prodPrimes m := by
            apply Finset.prod_pos
            intro p hp
            exact ((Finset.mem_filter.mp hp).2 : Nat.Prime p).pos
          apply Nat.le_of_dvd (mul_pos hpos (Nat.choose_pos hm))
          apply prodDvd (primes x)
          intro p hp
          obtain ⟨hi, pp⟩ := Finset.mem_filter.mp hp
          have hpx := Finset.mem_range.mp hi
          refine ⟨pp, ?_⟩
          by_cases hpm : p ≤ m
          · have hmem : p ∈ primes m :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pp⟩
            exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i : ℕ => i) hmem) _
          · refine dvd_mul_of_dvd_right ?_ _
            have hfact : p ∣ x.factorial := Nat.dvd_factorial pp.pos (by omega)
            have hid : x.choose m * m.factorial * (x - m).factorial = x.factorial := by
              first
              | exact Nat.choose_mul_factorial_mul_factorial hm
              | simpa only [mul_assoc, mul_left_comm, mul_comm] using
                  Nat.choose_mul_factorial_mul_factorial hm
            rw [← hid] at hfact
            have facLe (j : ℕ) : p ∣ j.factorial → p ≤ j := by
              first
              | exact pp.dvd_factorial.mp
              | exact (pp.dvd_factorial j).mp
              | induction j with
                | zero =>
                  intro h
                  have := Nat.le_of_dvd Nat.zero_lt_one (show p ∣ 1 from h)
                  have := pp.two_le
                  omega
                | succ j ih =>
                  rw [Nat.factorial_succ]
                  intro h
                  rcases pp.dvd_mul.mp h with h | h
                  · exact Nat.le_of_dvd (Nat.succ_pos _) h
                  · exact (ih h).trans (Nat.le_succ _)
            have hnfac (j : ℕ) (hj : j ≤ m) : ¬ p ∣ j.factorial :=
              fun h => hpm ((facLe j h).trans hj)
            exact (pp.dvd_mul.mp
              ((pp.dvd_mul.mp hfact).resolve_right (hnfac _ hx))).resolve_right
                (hnfac _ le_rfl)
        have productBound (k : ℕ) : prodPrimes k ≤ 4 ^ k := by
          induction k using Nat.strong_induction_on with
          | h x ih =>
            by_cases h : x ≤ 1
            · rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
                norm_num [prodPrimes, primes, Finset.prod_filter, Finset.prod_range_succ]
            let m := (x + 1) / 2
            have hm : m < x := by dsimp only [m]; omega
            have hx : x - m ≤ m := by dsimp only [m]; omega
            have hexp : 2 * m + (x - 1) ≤ 2 * x := by dsimp only [m]; omega
            have he : x - 1 + 1 = x := by omega
            have hchoose : x.choose m ≤ 2 ^ (x - 1) := by
              simpa only [he] using chooseBound (x - 1) m
            calc
              prodPrimes x ≤ prodPrimes m * x.choose m := step x m hm.le hx
              _ ≤ 4 ^ m * 2 ^ (x - 1) := Nat.mul_le_mul (ih m hm) hchoose
              _ = 2 ^ (2 * m + (x - 1)) := by rw [pow_add, pow_mul] <;> norm_num
              _ ≤ 2 ^ (2 * x) := by
                first
                | exact Nat.pow_le_pow_right (by decide) hexp
                | exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hexp
              _ = 4 ^ x := by rw [pow_mul] <;> norm_num
        exact productBound (2 * n)
    have hL : n ^ L.card ≤ (4 ^ (2 * n)) ^ 2 := calc
      n ^ L.card = ∏ p ∈ T n, (if n ≤ p ^ 2 then n else 1) := by
        simp only [L, ← Finset.prod_filter, Finset.prod_const]
      _ ≤ ∏ p ∈ T n, p ^ 2 := by
        apply Finset.prod_le_prod'
        intro p hp
        split_ifs with h
        · exact h
        · have pp : p.Prime := (Finset.mem_filter.mp hp).2
          exact Nat.succ_le_of_lt (pow_pos pp.pos _)
      _ = (∏ p ∈ T n, p) ^ 2 := by simp only [pow_two, Finset.prod_mul_distrib]
      _ ≤ _ := Nat.pow_le_pow_left hprim 2
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hn0 := lt_trans zero_lt_one hn'
    have hlog := Real.log_pos hn'
    have hl := Real.log_le_log (pow_pos hn0 L.card)
      (show (n : ℝ) ^ L.card ≤ ((4 : ℝ) ^ (2 * n)) ^ 2 by exact_mod_cast hL)
    have hs := Real.log_le_log hn0
      (show (n : ℝ) ≤ ((n.sqrt : ℝ) + 1) ^ 2 by exact_mod_cast hnext.le)
    simp only [Real.log_pow] at hl hs
    push_cast at hl hs
    have hsmall : Real.log n ≤ 2 * (n.sqrt : ℝ) := by
      linarith only [hs, Real.log_le_sub_one_of_pos (show 0 < (n.sqrt : ℝ) + 1 by positivity)]
    have hc' : (f n : ℝ) ≤ (n.sqrt : ℝ) + 1 + (L.card : ℝ) := by exact_mod_cast hc
    have hsq : (n.sqrt : ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
    have hroot : (n.sqrt : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (f n : ℝ) by positivity),
      abs_of_nonneg (div_nonneg hn0.le hlog.le), ← mul_div_assoc, le_div_iff₀ hlog]
    nlinarith only [hl, hsq, hroot, mul_le_mul_of_nonneg_right hc' hlog.le,
      mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (n.sqrt : ℝ) + 1 by positivity)]

end Erdos126
