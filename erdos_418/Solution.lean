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
# Erdos Problem 418: Browkin-Schinzel Non-Cototients (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/418.lean`
-/

@[expose] public section

namespace Erdos418

/--
A solution to erdos_418 was shown by Browkin and Schinzel [BrSc95] by showing that any integer of
the form $2^(k + 1)\cdot 509203$ is not of the form $n - \phi(n)$.
-/
theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  have evenφ {n : ℕ} (hn : 2 < n) : Even n.totient := by
    first | exact Nat.totient_even hn | exact Nat.totient_even n hn
  have powφ {p : ℕ} (hp : p.Prime) (a : ℕ) :
      (p ^ (a + 1)).totient = p ^ a * (p - 1) := by
    first | exact Nat.totient_prime_pow_succ hp a
          | simpa [mul_comm] using Nat.totient_prime_pow_succ hp a
  have strip {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
      ∃ a r : ℕ, n = p ^ a * r ∧ ¬ p ∣ r := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hd : p ∣ n
      · obtain ⟨s, hs⟩ := hd
        have hs₀ : 0 < s := by
          by_contra! hz
          have : s = 0 := by omega
          simp [this] at hs
          omega
        have hsn : s < n := by
          have := Nat.mul_le_mul_right s hp.two_le
          omega
        obtain ⟨a, r, ha, hr⟩ := ih s hsn hs₀
        exact ⟨a + 1, r, by rw [hs, ha, pow_succ]; ac_rfl, hr⟩
      · exact ⟨0, n, by simp, hd⟩
  have mulφ {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) :
      (p * n).totient = p * n.totient := by
    by_cases hz : n = 0
    · simp [hz]
    obtain ⟨a, r, h, hr⟩ := strip hp n (by omega)
    have hc := hp.coprime_iff_not_dvd.mpr hr
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at h
      exact (hr (h ▸ hd)).elim
    | succ a =>
      rw [h, ← mul_assoc, ← pow_succ', Nat.totient_mul (hc.pow_left _),
        Nat.totient_mul (hc.pow_left _), powφ hp, powφ hp, pow_succ] <;> ring
  have primeQ : Nat.Prime 509203 := by norm_num
  have onlyQ {p j : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hd : p ∣ 2 ^ j * 509203) :
      p = 509203 := by
    rcases hp.dvd_mul.mp hd with h | h
    · have ht : p ∣ 2 := by first | exact hp.dvd_of_dvd_pow h
      exact (h₂ (((Nat.dvd_prime Nat.prime_two).mp ht).resolve_left hp.ne_one)).elim
    · exact ((Nat.dvd_prime primeQ).mp h).resolve_left hp.ne_one
  have riesel (j p : ℕ) (hp : p.Prime) (he : p + 1 = 2 ^ j * 509203) : False := by
    have cover : ∀ i : Fin 24, ∃ d : Fin 242, 1 < d.val ∧
        (2 : ℕ) ^ 24 ≡ 1 [MOD d.val] ∧ 2 ^ i.val * 509203 ≡ 1 [MOD d.val] := by
      decide +kernel
    obtain ⟨d, hd, ht, hr⟩ := cover ⟨j % 24, Nat.mod_lt _ (by decide)⟩
    change 2 ^ (j % 24) * 509203 ≡ 1 [MOD d.val] at hr
    have hj : 2 ^ j * 509203 ≡ 1 [MOD d.val] := calc
      2 ^ j * 509203 = (2 ^ (j % 24) * (2 ^ 24) ^ (j / 24)) * 509203 := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ (2 ^ (j % 24) * 1 ^ (j / 24)) * 509203 [MOD d.val] :=
        ((Nat.ModEq.refl _).mul (ht.pow _)).mul (Nat.ModEq.refl _)
      _ ≡ 1 [MOD d.val] := by simpa only [one_pow, mul_one] using hr
    rw [← he] at hj
    have hdiv : d.val ∣ (p + 1) - 1 := by
      first | exact (Nat.modEq_iff_dvd' (show 1 ≤ p + 1 by omega)).mp hj.symm
            | exact (Nat.modEq_iff_dvd' (show 1 ≤ p + 1 by omega)).mp hj
    have hdp : d.val ∣ p := by simpa using hdiv
    have := d.isLt
    have hpos : 0 < (2 : ℕ) ^ j := by positivity
    rcases (Nat.dvd_prime hp).mp hdp with h | h <;> omega
  have base {m : ℕ} (ho : ¬ 2 ∣ m) (he : 2 * m = 1018406 + m.totient) : False := by
    let pass (z : ℕ) := (List.range (z.sqrt + 1)).all fun d =>
      decide (d = 1 ∨ d = z ∨ ¬ d ∣ z)
    -- For a product a of distinct primes with totient b, the last prime z is forced.
    let checkStep (prev : ℕ → ℕ → ℕ → Bool) (l a b : ℕ) : Bool :=
      let z := (1018406 - b) / (2 * a - b)
      decide (¬ (l ≤ z ∧ 2 * (a * z) = 1018406 + b * (z - 1) ∧ pass z = true)) &&
        (List.range ((1018406 / a).sqrt + 1 - l)).all (fun i =>
          let p := l + i
          if pass p = true then prev (p + 1) (a * p) (b * (p - 1)) else true)
    let check (t : ℕ) : ℕ → ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
        (fun _ _ _ => true) (fun _ prev => checkStep prev) t
    have checked : check 20 3 1 1 = true := by
      first
      | revert pass checkStep check
        decide +kernel
      | dsimp (config := { iota := false }) only [check, checkStep, pass] <;> decide +kernel
    have passes {z : ℕ} (hp : z.Prime) : pass z = true := by
      apply List.all_eq_true.mpr
      intro d _
      by_cases hd : d ∣ z
      · rcases (Nat.dvd_prime hp).mp hd with h | h <;> simp [h]
      · simp [hd]
    have cert (t : ℕ) : ∀ l a b x : ℕ, 3 ≤ l → 0 < a → b ≤ a → 1 < x →
        x ≤ 2 ^ t → a * x ≤ 1018406 → (∀ p : ℕ, p.Prime → p ∣ x → l ≤ p) →
        2 * (a * x) = 1018406 + b * x.totient → check t l a b = true → False := by
      induction t with
      | zero =>
        intro l a b x hl ha hb hx hf _ _ _ _
        simp only [pow_zero] at hf
        omega
      | succ t ih =>
        intro l a b x hl ha hb hx hf hbnd hmin eqn hcheck
        let z := (1018406 - b) / (2 * a - b)
        change checkStep (check t) l a b = true at hcheck
        have hc : (¬ (l ≤ z ∧ 2 * (a * z) = 1018406 + b * (z - 1) ∧ pass z = true)) ∧
            ∀ i ∈ List.range ((1018406 / a).sqrt + 1 - l),
              (if pass (l + i) = true then
                 check t (l + i + 1) (a * (l + i)) (b * (l + i - 1))
               else true) = true := by
          simpa only [checkStep, z, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            using hcheck
        by_cases hprime : x.Prime
        · rw [Nat.totient_prime hprime] at eqn
          have ha' : (2 * a - b) + b = 2 * a := by omega
          have hx' : (x - 1) + 1 = x := by omega
          have hlin : (2 * a - b) * x + b = 1018406 := by
            nlinarith only [eqn, congrArg (fun w : ℕ => w * x) ha',
              congrArg (fun w : ℕ => b * w) hx']
          have hz : z = x := by
            change (1018406 - b) / (2 * a - b) = x
            rw [← hlin, Nat.add_sub_cancel]
            exact Nat.mul_div_cancel_left x (by omega)
          apply hc.1
          rw [hz]
          exact ⟨hmin x hprime (dvd_refl _), eqn, passes hprime⟩
        let p := x.minFac
        have pp : p.Prime := Nat.minFac_prime (by omega)
        have hpx : p ∣ x := Nat.minFac_dvd x
        have hlp := hmin p pp hpx
        obtain ⟨y, hy⟩ := hpx
        have hyl : 1 < y := by
          by_contra! hn
          rcases (show y = 0 ∨ y = 1 by omega) with h | h
          · have hz : x = 0 := by simpa only [h, mul_zero] using hy
            omega
          · have hz : x = p := by simpa only [h, mul_one] using hy
            exact hprime (hz.symm ▸ pp)
        have hyd : y ∣ x := ⟨p, hy.trans (mul_comm _ _)⟩
        have least {s : ℕ} (hs : 2 ≤ s) (hd : s ∣ x) : p ≤ s :=
          Nat.minFac_le_of_dvd hs hd
        have hpy := least hyl hyd
        have hxle : x ≤ a * x := calc
          x = 1 * x := (one_mul x).symm
          _ ≤ a * x := Nat.mul_le_mul_right x (show 1 ≤ a from ha)
        have hs : p * p ≤ 1018406 / a := by
          apply (Nat.le_div_iff_mul_le ha).mpr
          rw [hy] at hbnd
          nlinarith only [hbnd, Nat.mul_le_mul_right a (Nat.mul_le_mul_left p hpy)]
        have hsqrt : p ≤ (1018406 / a).sqrt := by
          first | exact Nat.le_sqrt.mpr hs | exact Nat.le_sqrt.mpr (by simpa [pow_two] using hs)
        have hnd : ¬ p ∣ y := by
          intro h
          have e := eqn
          rw [hy, mulφ pp h] at e
          have dd : p ∣ 2 * (a * (p * y)) - b * (p * y.totient) :=
            Nat.dvd_sub (show p ∣ 2 * (a * (p * y)) from ⟨2 * a * y, by ring⟩)
              (show p ∣ b * (p * y.totient) from ⟨b * y.totient, by ring⟩)
          have dd' : p ∣ 1018406 := by simpa only [e, Nat.add_sub_cancel] using dd
          have hq := onlyQ (j := 1) pp (by omega) dd'
          have hh := Nat.mul_le_mul_left p hpy
          rw [hq] at hh hy
          omega
        apply ih (p + 1) (a * p) (b * (p - 1)) y (by omega) (Nat.mul_pos ha pp.pos)
          (Nat.mul_le_mul hb (Nat.sub_le _ _)) hyl
        · rw [pow_succ] at hf
          have := Nat.mul_le_mul_right y pp.two_le
          omega
        · simpa only [mul_assoc, ← hy] using hbnd
        · intro q hq hqd
          have hpq := least hq.two_le (hqd.trans hyd)
          have hne : p ≠ q := fun h => hnd (by simpa only [h] using hqd)
          omega
        · rw [hy, Nat.totient_mul (pp.coprime_iff_not_dvd.mpr hnd), Nat.totient_prime pp] at eqn
          simpa only [mul_assoc] using eqn
        · have hi : p - l < (1018406 / a).sqrt + 1 - l := by omega
          have hh := hc.2 (p - l) (List.mem_range.mpr hi)
          have hshift : l + (p - l) = p := by omega
          simpa only [hshift, if_pos (passes pp)] using hh
    have hle := Nat.totient_le m
    have hbnd : m ≤ 1018406 := by omega
    refine cert 20 3 1 1 m (by decide) (by decide) (by decide) (by omega)
      (by change m ≤ 1048576; omega) (by simpa using hbnd) ?_ (by simpa using he) checked
    intro p pp hd
    have := pp.two_le
    have h₂ : p ≠ 2 := fun h => ho (by simpa only [h] using hd)
    omega
  have high (k m : ℕ) (ho : ¬ 2 ∣ m)
      (he : 2 * m = 2 ^ (k + 2) * 509203 + m.totient) : False := by
    have hpos : 0 < (2 : ℕ) ^ k := by positivity
    have hk : 2 ^ (k + 2) * 509203 = 4 * (2 ^ k * 509203) := by rw [pow_add]; ring
    have hm : 2 < m := by rw [hk] at he; omega
    have h₄ : ¬ 4 ∣ m.totient := by
      rintro ⟨v, hv⟩
      apply ho
      exact ⟨2 ^ k * 509203 + v, by rw [hk, hv] at he; omega⟩
    let p := m.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have pd : p ∣ m := Nat.minFac_dvd m
    have po : ¬ 2 ∣ p := fun h => ho (h.trans pd)
    have pn : p ≠ 2 := by rintro h; exact po (by simp [h])
    have p₂ := pp.two_le
    obtain ⟨a, r, h, hr⟩ := strip pp m (by omega)
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at h
      exact hr (h ▸ pd)
    | succ a =>
      have hc : (p ^ (a + 1)).Coprime r := (pp.coprime_iff_not_dvd.mpr hr).pow_left _
      have ht : m.totient = p ^ a * (p - 1) * r.totient := by
        rw [h, Nat.totient_mul hc, powφ pp]
      have hr₁ : r = 1 := by
        by_contra hn
        have hr₀ : r ≠ 0 := by intro hz; rw [hz, mul_zero] at h; omega
        have hr₂ : r ≠ 2 := by
          intro hz
          exact ho ⟨p ^ (a + 1), by rw [h, hz, mul_comm]⟩
        obtain ⟨c, hc'⟩ := (show 2 ∣ p - 1 by omega)
        obtain ⟨v, hv⟩ := evenφ (n := r) (by omega)
        exact h₄ ⟨p ^ a * c * v, by rw [ht, hc', hv]; ring⟩
      rw [hr₁, mul_one] at h
      simp only [hr₁, Nat.totient_one, mul_one] at ht
      rw [ht, h, pow_succ] at he
      have hlin : p ^ a * (p + 1) = 2 ^ (k + 2) * 509203 := by
        have hp₁ : (p - 1) + 1 = p := by omega
        nlinarith only [he, congrArg (fun w : ℕ => p ^ a * w) hp₁]
      cases a with
      | zero =>
        simp only [pow_zero, one_mul] at hlin
        exact riesel _ p pp hlin
      | succ a =>
        have hd : p ∣ 2 ^ (k + 2) * 509203 := by
          rw [← hlin, pow_succ]
          exact ⟨p ^ a * (p + 1), by ring⟩
        have hq := onlyQ pp pn hd
        have hf : 127301 ∣ 2 ^ (k + 2) * 509203 := by
          rw [← hlin, hq]
          exact ⟨509203 ^ (a + 1) * 4, by ring⟩
        let q := Nat.minFac 127301
        have qp : q.Prime := Nat.minFac_prime (by decide)
        have qd : q ∣ 127301 := Nat.minFac_dvd _
        have qn : q ≠ 2 := fun h => (by decide : ¬ 2 ∣ 127301) (by simpa only [h] using qd)
        have := Nat.le_of_dvd (by decide : 0 < 127301) qd
        have hq' := onlyQ qp qn (qd.trans hf)
        omega
  rintro _ ⟨k, rfl⟩ ⟨n, hn⟩
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    have hk : 2 ^ (k + 1) * 509203 = 2 * (2 ^ k * 509203) := by rw [pow_succ]; ring
    have hpos : 0 < (2 : ℕ) ^ k := by positivity
    have hle := Nat.totient_le n
    have he : n = 2 ^ (k + 1) * 509203 + n.totient := by omega
    have hn' : 2 < n := by rw [hk] at he; omega
    obtain ⟨v, hv⟩ := evenφ hn'
    have hd : 2 ∣ n := ⟨2 ^ k * 509203 + v, by rw [hk] at he; omega⟩
    obtain ⟨m, hm⟩ := hd
    have hlt : m < n := by omega
    by_cases ho : 2 ∣ m
    · rw [hm, mulφ Nat.prime_two ho, hk] at he
      cases k with
      | zero =>
        norm_num at he
        have hm' : 2 < m := by omega
        obtain ⟨w, hw⟩ := evenφ hm'
        obtain ⟨u, hu⟩ := ho
        omega
      | succ k =>
        apply ih m hlt k
        omega
    · rw [hm, Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr ho),
        show (2 : ℕ).totient = 1 by decide, one_mul] at he
      cases k with
      | zero => exact base ho he
      | succ k => exact high k m ho he

end Erdos418
