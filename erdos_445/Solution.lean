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
# Erdős Problem 445

*References:*
- [erdosproblems.com/445](https://www.erdosproblems.com/445)
- [He00] Heath-Brown, D. R., Arithmetic applications of {K}loosterman sums. Nieuw Arch. Wiskd. (5)
  (2000), 380--384.
- [MathOverflow](https://mathoverflow.net/questions/69509/small-residue-classes-with-small-reciprocal)
-/

@[expose] public section

open Filter

namespace Erdos445

/--
The property that there exist $a,b\in(n,n+p^c)$ such that $ab\equiv 1\pmod{p}$.
-/

def Erdos445Prop (c : ℝ) (p n : ℕ) : Prop :=
  ∃ a b : ℕ,
    n < a ∧ (a : ℝ) < (n : ℝ) + (p : ℝ) ^ c ∧
    n < b ∧ (b : ℝ) < (n : ℝ) + (p : ℝ) ^ c ∧
    a * b ≡ 1 [MOD p]

/--
Heilbronn (unpublished) proved this for $c$ sufficiently close to $1$.
-/
theorem erdos_445.variants.heilbronn :
    ∃ c₀ < 1, ∀ c : ℝ, c > c₀ →
      ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℕ, Erdos445Prop c p n := by
  classical
  refine ⟨15 / 16, by norm_num, ?_⟩
  intro c hc
  filter_upwards [eventually_ge_atTop (100 ^ 16 : ℕ)] with p hpL
  intro hp n
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let F := ZMod p
  let q : ℝ := p
  let t := q ^ (1 / 16 : ℝ)
  have hq : 0 < q := by
    change 0 < (p : ℝ)
    exact_mod_cast hp.pos
  have ht : 0 ≤ t := Real.rpow_nonneg hq.le _
  have htq : t ^ 16 = q := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  have ht100 : (100 : ℝ) ≤ t := by
    by_contra! h
    have h₁ : t ^ 16 < (100 : ℝ) ^ 16 := by gcongr
    have h₂ : (100 : ℝ) ^ 16 ≤ q := by
      change (100 : ℝ) ^ 16 ≤ (p : ℝ)
      exact_mod_cast hpL
    linarith only [h₁, h₂, htq]
  let s := t ^ 8
  have hs : s ^ 2 = q := by
    calc
      _ = t ^ 16 := by dsimp only [s]; ring
      _ = q := htq
  have hs₁ : 1 ≤ s := by
    calc
      (1 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ t ^ 8 := by gcongr
  have hs₀ : 0 < s := by linarith only [hs₁]
  let m := ⌊t ^ 15 / 4⌋₊
  have hm : (m : ℝ) ≤ t ^ 15 / 4 := Nat.floor_le (by positivity)
  have hm' : t ^ 15 / 4 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht₁₅ : (8 : ℝ) ≤ t ^ 15 := by
    calc
      _ ≤ (100 : ℝ) ^ 15 := by norm_num
      _ ≤ _ := by gcongr
  have hmₗ : t ^ 15 ≤ 8 * (m : ℝ) := by linarith only [hm', ht₁₅]
  have hm₀ : 0 < (m : ℝ) := by linarith only [hmₗ, ht₁₅]
  have hmq : (m : ℝ) ≤ q := by
    have h : t ^ 15 ≤ t ^ 16 := by
      nlinarith only [mul_nonneg (pow_nonneg ht 15) (show 0 ≤ t - 1 by linarith only [ht100])]
    linarith only [hm, h, htq, ht₁₅]
  have hmp : m ≤ p := by exact_mod_cast (show (m : ℝ) ≤ (p : ℝ) from hmq)
  have hw : t ^ 15 ≤ (p : ℝ) ^ c := by
    calc
      _ = q ^ (15 / 16 : ℝ) := by
        dsimp only [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp.one_lt.le) hc.le
  have cardF : Fintype.card F = p := ZMod.card p
  have cardFr : (Fintype.card F : ℝ) = q := by simp [cardF, q]
  let U := (Finset.univ : Finset F).erase 0
  have cardU : (U.card : ℝ) = q - 1 := by
    have h : U.card = p - 1 := by simp [U, Finset.card_erase_of_mem, cardF]
    simp [h, Nat.cast_sub hp.one_lt.le, q]
  let cnt {α β : Type} [DecidableEq β] (S : Finset α) (g : α → β) (y : β) : ℝ :=
    ∑ x ∈ S, if g x = y then 1 else 0
  have push {α β : Type} [Fintype β] [DecidableEq β] (S : Finset α)
      (g : α → β) (w : β → ℝ) :
      (∑ y, cnt S g y * w y) = ∑ x ∈ S, w (g x) := by
    simp only [cnt, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have mass {α β : Type} [Fintype β] [DecidableEq β] (S : Finset α) (g : α → β) :
      (∑ y, cnt S g y) = (S.card : ℝ) := by
    simpa [nsmul_eq_mul] using push S g (fun _ => 1)
  have expand {α β : Type} [Fintype β] (S : Finset α) (a : α → β → ℝ) (w : β → ℝ) :
      (∑ y, (∑ x ∈ S, a x y) * w y) = ∑ x ∈ S, ∑ y, a x y * w y := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have squares {α : Type} [Fintype α] (v : α → ℝ) (a b : ℝ) :
      (∑ x, (a * v x - b) ^ 2) =
        a ^ 2 * (∑ x, v x ^ 2) - 2 * a * b * (∑ x, v x) +
          (Fintype.card α : ℝ) * b ^ 2 := by
    calc
      _ = ∑ x, (a ^ 2 * v x ^ 2 - 2 * a * b * v x + b ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, nsmul_eq_mul]
  have count_le {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P]
      (a : α) (r : ℝ) (hr : 0 ≤ r) (H : ∀ x ∈ S, P x → x = a ∧ 1 ≤ r) :
      (∑ x ∈ S, if P x then (1 : ℝ) else 0) ≤ r := by
    calc
      _ ≤ ∑ x ∈ S, if x = a then r else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        by_cases h : P x
        · obtain ⟨he, h₁⟩ := H x hx h
          simpa only [if_pos h, if_pos he] using h₁
        · rw [if_neg h]
          split <;> linarith
      _ ≤ _ := by by_cases h : a ∈ S <;> simp [h, hr]
  let f (k z : F) := z + k * z ^ 2
  let N (k : F) := cnt U (f k)
  have dot (k l : F) :
      (∑ y, N k y * N l y) ≤ q + (if k = l then q else 0) := by
    calc
      _ = ∑ z ∈ U, N l (f k z) := push U (f k) (N l)
      _ ≤ ∑ z ∈ U, ∑ r : F, if f l (r * z) = f k z then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro z hz
        have hz₀ : z ≠ 0 := (Finset.mem_erase.mp hz).1
        let e : F ≃ F :=
          ⟨(· * z), (· / z), fun x => (div_eq_iff hz₀).2 rfl,
            fun x => (eq_div_iff hz₀).1 (rfl : x / z = x / z)⟩
        let v (x : F) : ℝ := if f l x = f k z then 1 else 0
        change (∑ x ∈ U, v x) ≤ ∑ r : F, v (e r)
        rw [e.sum_comp v]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ => by dsimp only [v]; split <;> norm_num
      _ = ∑ r : F, ∑ z ∈ U, if f l (r * z) = f k z then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ ≤ ∑ r : F, ((1 : ℝ) + if r = 1 then (if k = l then q else 0) else 0) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases h : k = l ∧ r = 1
        · obtain ⟨rfl, rfl⟩ := h
          simp [cardU, nsmul_eq_mul] <;> linarith
        · apply le_trans (b := (1 : ℝ))
          · apply count_le U _ ((r - 1) / (k - l * r ^ 2)) 1 (by norm_num)
            intro z hz he
            have hz₀ : z ≠ 0 := (Finset.mem_erase.mp hz).1
            have h₀ : z * ((k - l * r ^ 2) * z - (r - 1)) = 0 := by
              dsimp only [f] at he
              linear_combination -he
            have h₁ := (mul_eq_zero.mp h₀).resolve_left hz₀
            have hd : k - l * r ^ 2 ≠ 0 := by
              intro hd
              have hr : r = 1 := by
                rw [hd] at h₁
                linear_combination -h₁
              exact h ⟨by simpa [hr, sub_eq_zero] using hd, hr⟩
            refine ⟨(eq_div_iff hd).2 ?_, le_rfl⟩
            linear_combination h₁
          · split_ifs <;> linarith
      _ = _ := by
        have diag :
            (∑ r : F, if r = 1 then (if k = l then q else 0) else 0) =
              (if k = l then q else 0) := by
          calc
            _ = (if (1 : F) = 1 then (if k = l then q else 0) else 0) := by
              apply Finset.sum_eq_single_of_mem (1 : F) (Finset.mem_univ _)
              intro r _ hr
              exact if_neg hr
            _ = _ := if_pos rfl
        simp only [Finset.sum_add_distrib, diag, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, cardFr]
  have mixing (D E : Finset F) :
      (∑ y ∈ E, ∑ k ∈ D, N k y) ≤ (E.card : ℝ) * D.card + 2 * q * s := by
    let d : ℝ := D.card
    let e : ℝ := E.card
    let R (y : F) := ∑ k ∈ D, N k y
    have hd : d ≤ q := by
      change (D.card : ℝ) ≤ (p : ℝ)
      exact_mod_cast (show D.card ≤ p by simpa only [cardF] using Finset.card_le_univ D)
    have he : e ≤ q := by
      change (E.card : ℝ) ≤ (p : ℝ)
      exact_mod_cast (show E.card ≤ p by simpa only [cardF] using Finset.card_le_univ E)
    have hd₀ : 0 ≤ d := by dsimp only [d]; positivity
    have tot : (∑ y, R y) = d * (q - 1) := by
      dsimp only [R]
      rw [Finset.sum_comm]
      simp only [N, mass, cardU, Finset.sum_const, nsmul_eq_mul, d]
    have mom : (∑ y, R y ^ 2) ≤ q * d ^ 2 + q * d := by
      calc
        _ = ∑ k ∈ D, ∑ y, N k y * R y := by
          simp only [pow_two]
          exact expand D N R
        _ = ∑ k ∈ D, ∑ l ∈ D, ∑ y, N k y * N l y := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [R, Finset.mul_sum]
          exact Finset.sum_comm
        _ ≤ ∑ k ∈ D, ∑ l ∈ D, (q + if k = l then q else 0) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => dot k l
        _ = _ := by
          have h (k : F) (hk : k ∈ D) :
              (∑ l ∈ D, (q + if k = l then q else 0)) = d * q + q := by
            have hdiag : (∑ l ∈ D, if k = l then q else 0) = q := by
              calc
                _ = (if k = k then q else 0) := by
                  apply Finset.sum_eq_single_of_mem k hk
                  intro l _ hlk
                  exact if_neg (Ne.symm hlk)
                _ = q := if_pos rfl
            simp only [Finset.sum_add_distrib, hdiag, Finset.sum_const, nsmul_eq_mul, d]
          rw [Finset.sum_congr rfl h]
          simp [d, nsmul_eq_mul] <;> ring
    have var : (∑ y, (R y - d) ^ 2) ≤ 3 * q ^ 2 := by
      have H := squares R 1 d
      simp only [one_mul, one_pow, mul_one, cardFr, tot] at H
      have h₂ : d ^ 2 ≤ q ^ 2 := by gcongr
      nlinarith only [H, mom, h₂, mul_le_mul_of_nonneg_left hd hq.le]
    have sub : (∑ y ∈ E, (R y - d) ^ 2) ≤ ∑ y, (R y - d) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have cert : 2 * s * ((∑ y ∈ E, R y) - e * d) ≤
        (∑ y ∈ E, (R y - d) ^ 2) + e * s ^ 2 := by
      calc
        _ = ∑ y ∈ E, 2 * s * (R y - d) := by
          simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, e]
        _ ≤ ∑ y ∈ E, ((R y - d) ^ 2 + s ^ 2) :=
          Finset.sum_le_sum fun y _ => by nlinarith only [sq_nonneg (R y - d - s)]
        _ = _ := by simp [Finset.sum_add_distrib, e, nsmul_eq_mul]
    have hes : e * s ^ 2 ≤ q ^ 2 := by
      rw [hs, pow_two]
      exact mul_le_mul_of_nonneg_right he hq.le
    have hqs : q * s ^ 2 = q ^ 2 := by rw [hs, pow_two]
    change (∑ y ∈ E, R y) ≤ e * d + 2 * q * s
    by_contra! H
    nlinarith only [mul_lt_mul_of_pos_left H (show 0 < 2 * s by positivity),
      cert, sub, var, hes, hqs]
  let A : Finset F := (Finset.range m).image (fun a : ℕ => (a : F))
  have cardA : A.card = m := by
    have inj : Set.InjOn (fun a : ℕ => (a : F)) (↑(Finset.range m) : Set ℕ) := by
      intro x hx y hy H
      have hx' : x < p := lt_of_lt_of_le (Finset.mem_range.mp hx) hmp
      have hy' : y < p := lt_of_lt_of_le (Finset.mem_range.mp hy) hmp
      change (x : ZMod p) = (y : ZMod p) at H
      calc
        x = (x : ZMod p).val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx']
        _ = (y : ZMod p).val := congrArg (ZMod.val : ZMod p → ℕ) H
        _ = y := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy']
    simpa [A] using Finset.card_image_of_injOn inj
  let D := A.product A
  have cardD : (D.card : ℝ) = (m : ℝ) ^ 2 := by simp [D, cardA, pow_two]
  let g (i : F × F) (z : F) : F × F := (z - i.1, z⁻¹ - i.2)
  let G (i : F × F) := cnt U (g i)
  let M (v : F × F) := ∑ i ∈ D, G i v
  let K (a x : F) := (x - a)⁻¹
  let V (a x : F) := (a - x)⁻¹
  have overlap (i j : F × F) : (∑ z ∈ U, G j (g i z)) ≤
      N (K i.1 j.1) (V i.2 j.2) + (if j = i then q else 0) := by
    calc
      _ ≤ ∑ z ∈ U, ((if f (K i.1 j.1) z = V i.2 j.2 then (1 : ℝ) else 0) +
          if j = i then 1 else 0) := by
        apply Finset.sum_le_sum
        intro z hz
        apply count_le U (fun w => g j w = g i z) (z + (j.1 - i.1)) _
          (by split_ifs <;> norm_num)
        intro w hw he
        have hx : w - j.1 = z - i.1 := congrArg Prod.fst he
        have hy : w⁻¹ - j.2 = z⁻¹ - i.2 := congrArg Prod.snd he
        refine ⟨by linear_combination hx, ?_⟩
        by_cases hji : j = i
        · rw [if_pos hji]
          split_ifs <;> norm_num
        · have hwz : w ≠ z := by
            intro h
            apply hji
            apply Prod.ext
            · rw [h] at hx
              linear_combination -hx
            · rw [h] at hy
              linear_combination -hy
          have hd : j.1 - i.1 = w - z := by linear_combination -hx
          have he' : i.2 - j.2 = z⁻¹ - w⁻¹ := by linear_combination hy
          have hw₀ : w ≠ 0 := (Finset.mem_erase.mp hw).1
          have hz₀ : z ≠ 0 := (Finset.mem_erase.mp hz).1
          have frac : z⁻¹ - w⁻¹ = (w - z) / (w * z) := by
            apply (eq_div_iff (mul_ne_zero hw₀ hz₀)).2
            calc
              _ = (z⁻¹ * z) * w - (w⁻¹ * w) * z := by ring
              _ = w - z := by
                simp only [inv_mul_cancel₀ hw₀, inv_mul_cancel₀ hz₀, one_mul]
          have H : f (K i.1 j.1) z = V i.2 j.2 := by
            dsimp only [f, K, V]
            have hd₀ : w - z ≠ 0 := sub_ne_zero.mpr hwz
            rw [hd, he', frac, inv_div]
            apply (eq_div_iff hd₀).2
            calc
              (z + (w - z)⁻¹ * z ^ 2) * (w - z) =
                  z * (w - z) + ((w - z)⁻¹ * (w - z)) * z ^ 2 := by ring
              _ = z * (w - z) + 1 * z ^ 2 := by rw [inv_mul_cancel₀ hd₀]
              _ = w * z := by ring
          simp [H, hji]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        apply add_le_add (le_refl _)
        by_cases h : j = i <;> simp [h, cardU, nsmul_eq_mul] <;> linarith
  have row (i : F × F) (hi : i ∈ D) :
      (∑ v, G i v * M v) ≤ (m : ℝ) ^ 2 + 3 * q * s := by
    have injK (a : F) : Function.Injective (K a) := by
      intro x y h
      change (x - a)⁻¹ = (y - a)⁻¹ at h
      have he : x - a = y - a := by
        calc
          x - a = ((x - a)⁻¹)⁻¹ := (inv_inv (x - a)).symm
          _ = ((y - a)⁻¹)⁻¹ := congrArg (fun z : F => z⁻¹) h
          _ = y - a := inv_inv (y - a)
      calc
        x = x - a + a := (sub_add_cancel x a).symm
        _ = y - a + a := congrArg (fun z : F => z + a) he
        _ = y := sub_add_cancel y a
    have hk : Function.Injective (K i.1) := injK i.1
    have hv : Function.Injective (V i.2) := by
      intro x y h
      change (i.2 - x)⁻¹ = (i.2 - y)⁻¹ at h
      have he : i.2 - x = i.2 - y := by
        calc
          i.2 - x = ((i.2 - x)⁻¹)⁻¹ := (inv_inv (i.2 - x)).symm
          _ = ((i.2 - y)⁻¹)⁻¹ := congrArg (fun z : F => z⁻¹) h
          _ = i.2 - y := inv_inv (i.2 - y)
      have hx : i.2 - x + x = i.2 := sub_add_cancel i.2 x
      have hy : i.2 - y + y = i.2 := sub_add_cancel i.2 y
      rw [he] at hx
      exact add_left_cancel (hx.trans hy.symm)
    have hN : (∑ j ∈ D, N (K i.1 j.1) (V i.2 j.2)) ≤ (m : ℝ) ^ 2 + 2 * q * s := by
      have pairSum (w : F × F → ℝ) :
          (∑ j ∈ A ×ˢ A, w j) = ∑ x ∈ A, ∑ y ∈ A, w (x, y) := by
        apply Finset.sum_product
      have imageSum (φ : F → F) (hφ : Function.Injective φ) (w : F → ℝ) :
          (∑ z ∈ A.image φ, w z) = ∑ x ∈ A, w (φ x) := by
        apply Finset.sum_image
        intro x _ y _ hxy
        exact hφ hxy
      have cardK : (A.image (K i.1)).card = m :=
        (Finset.card_image_of_injOn hk.injOn).trans cardA
      have cardV : (A.image (V i.2)).card = m :=
        (Finset.card_image_of_injOn hv.injOn).trans cardA
      calc
        _ = ∑ x ∈ A, ∑ y ∈ A, N (K i.1 x) (V i.2 y) :=
          pairSum (fun j => N (K i.1 j.1) (V i.2 j.2))
        _ = ∑ y ∈ A, ∑ x ∈ A, N (K i.1 x) (V i.2 y) := Finset.sum_comm
        _ = ∑ y ∈ A, ∑ k ∈ A.image (K i.1), N k (V i.2 y) := by
          apply Finset.sum_congr rfl
          intro y _
          exact (imageSum (K i.1) hk (fun k => N k (V i.2 y))).symm
        _ = ∑ y ∈ A.image (V i.2), ∑ k ∈ A.image (K i.1), N k y :=
          (imageSum (V i.2) hv (fun y => ∑ k ∈ A.image (K i.1), N k y)).symm
        _ ≤ _ := by
          simpa only [cardV, cardK, pow_two] using
            mixing (A.image (K i.1)) (A.image (V i.2))
    have hδ : (∑ j ∈ D, if j = i then q else 0) = q := by
      calc
        _ = (if i = i then q else 0) := by
          apply Finset.sum_eq_single_of_mem i hi
          intro j _ hji
          exact if_neg hji
        _ = q := if_pos rfl
    calc
      _ = ∑ z ∈ U, M (g i z) := push U (g i) M
      _ = ∑ j ∈ D, ∑ z ∈ U, G j (g i z) := Finset.sum_comm
      _ ≤ ∑ j ∈ D, (N (K i.1 j.1) (V i.2 j.2) + if j = i then q else 0) :=
        Finset.sum_le_sum fun j _ => overlap i j
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        nlinarith only [hN, hδ, mul_nonneg hq.le (sub_nonneg.mpr hs₁)]
  have totM : (∑ v, M v) = (m : ℝ) ^ 2 * (q - 1) := by
    dsimp only [M]
    rw [Finset.sum_comm]
    simp only [G, mass, cardU, Finset.sum_const, nsmul_eq_mul, cardD]
  have momM : (∑ v, M v ^ 2) ≤ (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 + 3 * q * s) := by
    calc
      _ = ∑ i ∈ D, ∑ v, G i v * M v := by
        simp only [pow_two]
        exact expand D G M
      _ ≤ ∑ _i ∈ D, ((m : ℝ) ^ 2 + 3 * q * s) :=
        Finset.sum_le_sum fun i hi => row i hi
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, cardD]
  have upper : (∑ v, (q * M v - (m : ℝ) ^ 2) ^ 2) ≤
      3 * q ^ 3 * s * (m : ℝ) ^ 2 + 2 * q * (m : ℝ) ^ 4 := by
    have hcard : (Fintype.card (F × F) : ℝ) = q ^ 2 := by
      simp [Fintype.card_prod, cardF, q, pow_two]
    have H := squares M q ((m : ℝ) ^ 2)
    rw [totM, hcard] at H
    nlinarith only [H, mul_le_mul_of_nonneg_left momM (sq_nonneg q)]
  by_contra bad
  let B (d : ℕ) := A.image (fun x : F => ((d + 1 : ℕ) : F) + x)
  have cardB (d : ℕ) : (B d).card = m := by
    have h : Function.Injective (fun x : F => ((d + 1 : ℕ) : F) + x) :=
      fun _ _ he => add_left_cancel he
    exact (Finset.card_image_of_injOn h.injOn).trans cardA
  have liftSum {d : ℕ} {x a : F} (hx : x ∈ B d) (ha : a ∈ A) :
      ∃ k : ℕ, d < k ∧ k < d + 2 * m ∧ (k : F) = x + a := by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    simp only [Finset.mem_range] at hu hi
    refine ⟨d + 1 + u + i, by omega, by omega, ?_⟩
    change ((d + 1 + u + i : ℕ) : ZMod p) =
      (((d + 1 : ℕ) : ZMod p) + (u : ZMod p)) + (i : ZMod p)
    simp only [Nat.cast_add]
  have hlen : 4 * m ≤ ⌊(p : ℝ) ^ c⌋₊ := by
    by_contra! h
    have h' : (⌊(p : ℝ) ^ c⌋₊ : ℝ) + 1 ≤ 4 * (m : ℝ) := by
      exact_mod_cast (show ⌊(p : ℝ) ^ c⌋₊ + 1 ≤ 4 * m by omega)
    linarith only [h', hm, hw, Nat.lt_floor_add_one ((p : ℝ) ^ c)]
  have width {k : ℕ} (hk : k < n + ⌊(p : ℝ) ^ c⌋₊) :
      (k : ℝ) < n + (p : ℝ) ^ c := by
    have hk' : (k : ℝ) < (n : ℝ) + (⌊(p : ℝ) ^ c⌋₊ : ℝ) := by exact_mod_cast hk
    have hle : (⌊(p : ℝ) ^ c⌋₊ : ℝ) ≤ (p : ℝ) ^ c :=
      Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    linarith only [hk', hle]
  have miss {x y a b : F} (hx : x ∈ B n) (hy : y ∈ B (n + 2 * m))
      (ha : a ∈ A) (hb : b ∈ A) : (x + a) * (y + b) ≠ 1 := by
    intro he
    obtain ⟨k, hkn, hke, hkF⟩ := liftSum hx ha
    obtain ⟨l, hls, hle, hlF⟩ := liftSum hy hb
    have hkl : k < l := hke.trans hls
    have hln : n < l := hkn.trans hkl
    have hkf : k < n + ⌊(p : ℝ) ^ c⌋₊ := by omega
    have hlf : l < n + ⌊(p : ℝ) ^ c⌋₊ := by omega
    have hkr : (n : ℝ) < (k : ℝ) := by exact_mod_cast hkn
    have hlr : (n : ℝ) < (l : ℝ) := by exact_mod_cast hln
    have hkw := width hkf
    have hlw := width hlf
    have hmul : (k : ZMod p) * (l : ZMod p) = 1 := by
      change (k : F) * (l : F) = 1
      rw [hkF, hlF, he]
    have modcast (u v : ℕ) (e : (u : ZMod p) = (v : ZMod p)) : u % p = v % p := by
      calc
        u % p = (u : ZMod p).val := by rw [ZMod.val_natCast]
        _ = (v : ZMod p).val := congrArg (ZMod.val : ZMod p → ℕ) e
        _ = v % p := by rw [ZMod.val_natCast]
    have hone : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    have hrem : (k * l) % p = 1 := by
      calc
        _ = 1 % p := modcast (k * l) 1 (by simpa only [Nat.cast_mul, Nat.cast_one] using hmul)
        _ = 1 := hone
    apply bad
    unfold Erdos445Prop
    refine ⟨k, ?_⟩
    simp (config := { failIfUnchanged := false }) only
      [Set.mem_Ioo, Set.mem_Icc, Set.mem_Ioc, Set.mem_Ico, hkn, hkn.le, hkr, hkr.le,
        hkw, hkw.le, hkf, hkf.le, true_and, and_true]
    refine ⟨l, ?_⟩
    simp [Set.mem_Ioo, Nat.ModEq, hkn, hln, hkr, hlr, hkw, hlw, hkn.le, hln.le,
      hkr.le, hlr.le, hkw.le, hlw.le, hkf, hlf, hkf.le, hlf.le, hkl, hkl.ne, hkl.le,
      hone, hrem, Nat.cast_mul, hmul]
  let T := (B n).product (B (n + 2 * m))
  have cardT : (T.card : ℝ) = (m : ℝ) ^ 2 := by simp [T, cardB, pow_two]
  have zeroM (v : F × F) (hv : v ∈ T) : M v = 0 := by
    have hv' : v.1 ∈ B n ∧ v.2 ∈ B (n + 2 * m) := Finset.mem_product.mp hv
    change (∑ i ∈ D, G i v) = 0
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i.1 ∈ A ∧ i.2 ∈ A := Finset.mem_product.mp hi
    change (∑ z ∈ U, if g i z = v then (1 : ℝ) else 0) = 0
    apply Finset.sum_eq_zero
    intro z hz
    apply if_neg
    intro e
    have hx : z - i.1 = v.1 := congrArg Prod.fst e
    have hy : z⁻¹ - i.2 = v.2 := congrArg Prod.snd e
    have hx' : v.1 + i.1 = z := by rw [← hx, sub_add_cancel]
    have hy' : v.2 + i.2 = z⁻¹ := by rw [← hy, sub_add_cancel]
    exact miss hv'.1 hv'.2 hi'.1 hi'.2 (by
      rw [hx', hy']
      exact mul_inv_cancel₀ ((Finset.mem_erase.mp hz).1))
  have lower : (m : ℝ) ^ 6 ≤ ∑ v, (q * M v - (m : ℝ) ^ 2) ^ 2 := by
    calc
      _ = (T.card : ℝ) * (0 - (m : ℝ) ^ 2) ^ 2 := by rw [cardT]; ring
      _ = ∑ _v ∈ T, (0 - (m : ℝ) ^ 2) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ v ∈ T, (q * M v - (m : ℝ) ^ 2) ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [zeroM v hv, mul_zero]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        fun _ _ _ => sq_nonneg _
  have hcut : (m : ℝ) ^ 4 ≤ 3 * q ^ 3 * s + 2 * q * (m : ℝ) ^ 2 := by
    by_contra! H
    nlinarith only [lower.trans upper, mul_lt_mul_of_pos_right H (pow_pos hm₀ 2)]
  have hm4t : (m : ℝ) ^ 4 ≤ 5 * t ^ 56 := by
    have hm2q : (m : ℝ) ^ 2 ≤ q ^ 2 := by gcongr
    calc
      _ ≤ 5 * q ^ 3 * s := by
        nlinarith only [hcut, mul_le_mul_of_nonneg_left hm2q hq.le,
          mul_nonneg (pow_nonneg hq.le 3) (sub_nonneg.mpr hs₁)]
      _ = 5 * (t ^ 16) ^ 3 * t ^ 8 := by rw [htq]
      _ = 5 * t ^ 56 := by ring
  have hpow : (t ^ 15) ^ 4 ≤ (8 * (m : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (pow_nonneg ht 15) hmₗ 4
  have hconst : (20480 : ℝ) < t ^ 4 := by
    calc
      (20480 : ℝ) < 100 ^ 4 := by norm_num
      _ ≤ t ^ 4 := by gcongr
  have htpos : 0 < t := by linarith only [ht100]
  nlinarith only [hpow, hm4t, mul_lt_mul_of_pos_right hconst (pow_pos htpos 56)]

/-- Small example: for $p=5$, $c=1$, $n=0$, the pair $(2,3) \in (0,5)$ satisfies
$2 \cdot 3 = 6 \equiv 1 \pmod{5}$. -/
theorem erdos_445.test.small_example : Erdos445Prop 1 5 1 := by
  refine ⟨2, 3, by omega, ?_, by omega, ?_, by decide⟩
  all_goals simp only [Real.rpow_one]; norm_num

end Erdos445
