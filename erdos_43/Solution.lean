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
# Erdős Problem 43

*Reference:* [erdosproblems.com/43](https://www.erdosproblems.com/43)
-/

@[expose] public section


/-- A Sidon set is a set, such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

open scoped Classical

/-- The maximum size of a Sidon set in the supplied `Finset`. -/
noncomputable def maxSidonSubsetCard {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Finset

namespace Set

theorem IsSidon.subset {α : Type*} [AddCommMonoid α] {A B : Set α}
    (hB : IsSidon B) (hAB : A ⊆ B) : IsSidon A :=
  fun _ _ _ _ _ _ _ _ _ ↦ hB _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) ‹_›

end Set

namespace Finset

theorem le_maxSidonSubsetCard_iff {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (n : ℕ) (hn : 0 < n) (A : Finset α) :
    n ≤ A.maxSidonSubsetCard ↔
      ∃ B ⊆ A, B.card = n ∧ IsSidon (B : Set α) := by
  classical
  rw [Finset.maxSidonSubsetCard, Finset.le_sup_iff hn]
  constructor
  · rintro ⟨B, hB, hnB⟩
    obtain ⟨C, hCB, hC⟩ := Finset.exists_subset_card_eq hnB
    obtain ⟨hBA, hB⟩ := Finset.mem_filter.mp hB
    exact ⟨C, hCB.trans (Finset.mem_powerset.mp hBA), hC,
      Set.IsSidon.subset hB (Finset.coe_subset.mpr hCB)⟩
  · rintro ⟨B, hBA, rfl, hB⟩
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hB⟩, le_rfl⟩

end Finset

open scoped Pointwise

namespace Erdos43

/--
Let $f(N)$ be the maximum possible size of a Sidon set in $\{1,\ldots,N\}$.
-/

noncomputable abbrev f (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/--
If $A$ and $B$ are equal-sized Sidon sets in $\{1,\ldots,N\}$ with
$(A-A)\cap(B-B)=\{0\}$, can the bound be improved to
$$\binom{\lvert A\rvert}{2}+\binom{\lvert B\rvert}{2}
    \leq (1-c+o(1))\binom{f(N)}{2}$$
for some constant $c>0$?

The answer is no; the Erdős Problems page records a negative answer due to Barreto.
-/
theorem erdos_43.parts.ii :
    ¬ ∃ᵉ (c > 0), ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ N in Filter.atTop, ∀ (A B : Finset ℕ),
      A ⊆ Finset.Icc 1 N →
      B ⊆ Finset.Icc 1 N →
      IsSidon (A : Set ℕ) →
      IsSidon (B : Set ℕ) →
      A.card = B.card →
      (A - A) ∩ (B - B) = {0} →
      ((A.card.choose 2 + B.card.choose 2 : ℕ) : ℝ) ≤
        (1 - c + o N) * ((f N).choose 2 : ℝ) := by
  classical
  have pack (N K : ℕ) (D : Finset ℕ) (hD : D ⊆ Finset.Icc 1 N)
      (hs : IsSidon (D : Set ℕ)) :
      K * D.card ^ 2 ≤ (K + 1) * (N + K * D.card) := by
    let k := K * D.card
    let R := Finset.range k
    let U := Finset.range (N + k)
    let T (i : ℕ) := D.image (fun a => a + i)
    have hU {i : ℕ} (hi : i ∈ R) : T i ⊆ U := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have ha' := (Finset.mem_Icc.mp (hD ha)).2
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    have hcard (i : ℕ) : (T i).card = D.card := by
      apply Finset.card_image_of_injective
      intro a b h
      exact Nat.add_right_cancel h
    have overlap {i j : ℕ} (hij : i ≠ j) : (T i ∩ T j).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
      obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
      obtain ⟨d, hd, hdy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
      rcases hs a ha b hb d hd c hc (by omega) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    let v (i z : ℕ) : ℕ := if z ∈ T i then 1 else 0
    let d (z : ℕ) := R.sum (fun i => v i z)
    have count (s : Finset ℕ) (h : s ⊆ U) :
        U.sum (fun z => if z ∈ s then 1 else 0) = s.card := by
      have hf : U.filter (· ∈ s) = s := by
        ext z
        rw [Finset.mem_filter]
        exact ⟨And.right, fun hz => ⟨h hz, hz⟩⟩
      rw [← Finset.sum_filter, hf] <;> simp
    have total : U.sum d = k * D.card := by
      dsimp only [d]
      rw [Finset.sum_comm]
      calc
        _ = R.sum (fun _ => D.card) :=
          Finset.sum_congr rfl fun i hi => (count _ (hU hi)).trans (hcard i)
        _ = _ := by simp [R, nsmul_eq_mul]
    have cross (i j : ℕ) (hi : i ∈ R) :
        U.sum (fun z => v i z * v j z) ≤ (if i = j then D.card else 0) + 1 := by
      calc
        _ = (T i ∩ T j).card := by
          have h : T i ∩ T j ⊆ U := by
            intro z hz
            exact hU hi (Finset.mem_inter.mp hz).1
          rw [← count _ h]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z ∈ T i <;> simp [v, hz]
        _ ≤ _ := by
          by_cases h : i = j
          · subst j
            simp [hcard]
          · simpa [h] using overlap h
    have squares : U.sum (fun z => d z ^ 2) ≤ k * (D.card + k) := by
      calc
        _ = R.sum (fun i => R.sum (fun j => U.sum (fun z => v i z * v j z))) := by
          simp only [d, pow_two, Finset.sum_mul]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]
        _ ≤ R.sum (fun i => R.sum (fun j => (if i = j then D.card else 0) + 1)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => cross i j hi
        _ = R.sum (fun _ => D.card + k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [Finset.sum_add_distrib, hi, show R.card = k from Finset.card_range k]
        _ = _ := by simp [R, nsmul_eq_mul]
    have h : U.sum (fun z => 2 * (K + 1) * d z) ≤
        U.sum (fun z => d z ^ 2 + (K + 1) ^ 2) := by
      refine Finset.sum_le_sum fun z _ => ?_
      zify
      nlinarith only [sq_nonneg ((d z : ℤ) - ((K : ℤ) + 1))]
    rw [← Finset.mul_sum, total, Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
      show U.card = N + k from Finset.card_range _] at h
    have hh := h.trans (Nat.add_le_add_right squares _)
    dsimp only [k] at hh
    have hmul : (K + 1) * (K * D.card ^ 2) ≤
        (K + 1) * ((K + 1) * (N + K * D.card)) := by nlinarith only [hh]
    by_contra! hl
    exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hl (Nat.succ_pos K))
  rintro ⟨c, hc, o, ho, H⟩
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1
    ((ho.bound (show 0 < c / 2 by positivity)).and H)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / c + 1)
  have hK₁ : (1 : ℝ) ≤ K := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hc]
  have hKc : (4 : ℝ) < (K : ℝ) * c := (div_lt_iff₀ hc).mp (by linarith)
  obtain ⟨p, hpL, hp⟩ := Nat.exists_infinite_primes (2 * (L + (K + 1) * (K + 3) + 3))
  obtain ⟨q, hq'⟩ := hp.odd_of_ne_two (by omega)
  have hpq : p = 2 * q + 1 := by omega
  have hq : 0 < q := by omega
  have hlarge : (K + 1) * (K + 3) < q := by omega
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := by
    apply IsCyclic.exists_generator
  have hord' : orderOf g = p - 1 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
      using orderOf_eq_card_of_forall_mem_zpowers hg
  have hord : orderOf g = 2 * q := by omega
  let u (i : ℕ) : ZMod p := (g : ZMod p) ^ i
  let v (i : ℕ) := ((i : ZMod p) - u i).val
  let r (i : ℕ) := i + (2 * q) * v i
  have h2q : ((2 * q : ℕ) : ZMod p) + 1 = 0 := by
    have h : ((2 * q + 1 : ℕ) : ZMod p) = 0 := by rw [← hpq] <;> simp
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hr (i : ℕ) : (r i : ZMod p) = u i := by
    have hv : (v i : ZMod p) = (i : ZMod p) - u i := by
      dsimp only [v]
      exact ZMod.natCast_zmod_val _
    dsimp only [r]
    rw [Nat.cast_add, Nat.cast_mul, hv]
    calc
      (i : ZMod p) + ((2 * q : ℕ) : ZMod p) * ((i : ZMod p) - u i) =
          u i + ((i : ZMod p) - u i) * (((2 * q : ℕ) : ZMod p) + 1) := by ring
      _ = u i + ((i : ZMod p) - u i) * 0 := by rw [h2q]
      _ = u i := by rw [mul_zero, add_zero]
  have hper : (g : ZMod p) ^ (2 * q) = 1 := by
    simpa [hord] using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) (pow_orderOf_eq_one g)
  have hpow (i : ℕ) : (g : ZMod p) ^ r i = u i := by
    dsimp only [r]
    rw [pow_add, pow_mul, hper, one_pow, mul_one]
  have injLE {i j : ℕ} (hij : i ≤ j) (hj : j < 2 * q) (he : u i = u j) : i = j := by
    by_contra hn
    have he' : g ^ i = g ^ j := Units.ext (by simpa [u] using he)
    have h : g ^ i * g ^ (j - i) = g ^ i * 1 := by
      rw [← pow_add, show i + (j - i) = j by omega, mul_one, he']
    have hd : orderOf g ∣ j - i := by
      apply orderOf_dvd_of_pow_eq_one
      exact mul_left_cancel h
    have := Nat.le_of_dvd (show 0 < j - i by omega) hd
    omega
  have inj {i j : ℕ} (hi : i < 2 * q) (hj : j < 2 * q) (h : u i = u j) : i = j :=
    (le_total i j).elim (fun e => injLE e hj h) (fun e => (injLE e hi h.symm).symm)
  have sid {i j k l : ℕ} (hi : i < 2 * q) (hj : j < 2 * q) (hk : k < 2 * q)
      (hl : l < 2 * q) (h : r i + r j = r k + r l) :
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    have hs := congrArg (fun n : ℕ => (n : ZMod p)) h
    have hm := congrArg (fun n : ℕ => (g : ZMod p) ^ n) h
    simp only [Nat.cast_add, hr] at hs
    simp only [pow_add, hpow] at hm
    have hz : (u i - u k) * (u i - u l) = 0 := by linear_combination (u i) * hs - hm
    rcases mul_eq_zero.mp hz with e | e
    · have he := sub_eq_zero.mp e
      exact Or.inl ⟨inj hi hk he, inj hj hl (by linear_combination hs - he)⟩
    · have he := sub_eq_zero.mp e
      exact Or.inr ⟨inj hi hl he, inj hj hk (by linear_combination hs - he)⟩
  let a (b i : ℕ) := i + q * v (2 * i + b) + 1
  let T (b : ℕ) := (Finset.range q).image (a b)
  have liftA (b i : ℕ) : 2 * a b i + b = r (2 * i + b) + 2 := by
    dsimp only [a, r]
    ring
  have transfer {b e i j k l : ℕ} (hb : b ≤ 1) (he : e ≤ 1)
      (hi : i < q) (hj : j < q) (hk : k < q) (hl : l < q)
      (h : a b i + a e j = a b k + a e l) :
      (i = k ∧ j = l) ∨ (b = e ∧ i = l ∧ j = k) := by
    have hh : r (2 * i + b) + r (2 * j + e) = r (2 * k + b) + r (2 * l + e) := by
      have h₁ := liftA b i
      have h₂ := liftA e j
      have h₃ := liftA b k
      have h₄ := liftA e l
      omega
    rcases sid (by omega) (by omega) (by omega) (by omega) hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · have hil : i = l := by omega
      exact Or.inr ⟨by omega, hil, by omega⟩
  have mem {b x : ℕ} (hx : x ∈ T b) : ∃ i < q, a b i = x := by
    simpa only [T, Finset.mem_image, Finset.mem_range] using hx
  have subT (b : ℕ) : T b ⊆ Finset.Icc 1 (p * q) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem hx
    have hv : v (2 * i + b) < p := ZMod.val_lt _
    have ht := Nat.mul_le_mul_left q (show v (2 * i + b) + 1 ≤ p by omega)
    apply Finset.mem_Icc.mpr
    dsimp only [a]
    exact ⟨by omega, by nlinarith only [ht, show i + 1 ≤ q from hi]⟩
  have cardT {b : ℕ} (hb : b ≤ 1) : (T b).card = q := by
    calc
      _ = (Finset.range q).card := by
        apply Finset.card_image_of_injOn
        intro i hi j hj h
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        rcases transfer hb hb hi' hi' hj' hi' (by rw [h]) with hh | hh
        · exact hh.1
        · exact hh.2.2
      _ = q := Finset.card_range _
  have sidT {b : ℕ} (hb : b ≤ 1) : IsSidon (T b : Set ℕ) := by
    intro x hx y hy z hz w hw h
    obtain ⟨i, hi, rfl⟩ := mem hx
    obtain ⟨j, hj, rfl⟩ := mem hy
    obtain ⟨k, hk, rfl⟩ := mem hz
    obtain ⟨l, hl, rfl⟩ := mem hw
    rcases transfer hb hb hi hk hj hl h with ⟨e₁,e₂⟩ | ⟨_,e₁,e₂⟩
    · exact Or.inl ⟨congrArg (a b) e₁, congrArg (a b) e₂⟩
    · exact Or.inr ⟨congrArg (a b) e₁, congrArg (a b) e₂⟩
  have diff : (T 0 - T 0) ∩ (T 1 - T 1) = {0} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sub, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨y, hy, z, hz, hx⟩, ⟨w, hw, t, ht, hx'⟩⟩
      obtain ⟨i, hi, rfl⟩ := mem hy
      obtain ⟨j, hj, rfl⟩ := mem hz
      obtain ⟨k, hk, rfl⟩ := mem hw
      obtain ⟨l, hl, rfl⟩ := mem ht
      by_contra hn
      rcases transfer (b := 0) (e := 1) (by decide) (by decide) hi hl hj hk
        (by omega) with ⟨h, _⟩ | ⟨h, _⟩
      · subst j
        omega
      · omega
    · rintro rfl
      have hm (b : ℕ) : a b 0 ∈ T b :=
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hq, rfl⟩
      exact ⟨⟨_, hm 0, _, hm 0, Nat.sub_self _⟩, ⟨_, hm 1, _, hm 1, Nat.sub_self _⟩⟩
  let m := f (p * q)
  have c₀ : (T 0).card = q := cardT (by decide)
  have c₁ : (T 1).card = q := cardT (by decide)
  have hqm : q ≤ m := (Finset.le_maxSidonSubsetCard_iff q hq _).2
    ⟨T 0, subT 0, c₀, sidT (by decide)⟩
  have hm : 0 < m := lt_of_lt_of_le hq hqm
  obtain ⟨D, hD, hcardD, hsD⟩ :=
    (Finset.le_maxSidonSubsetCard_iff m hm (Finset.Icc 1 (p * q))).1 (le_refl _)
  have hnat : K * m ^ 2 ≤ (K + 1) * (p * q + K * m) := by
    simpa only [hcardD] using pack (p * q) K D hD hsD
  have hpack : (K : ℝ) * (m : ℝ) ^ 2 ≤
      ((K : ℝ) + 1) * ((p : ℝ) * q + (K : ℝ) * m) := by exact_mod_cast hnat
  rw [show (p : ℝ) = 2 * (q : ℝ) + 1 by exact_mod_cast hpq] at hpack
  have hLN : L ≤ p * q := by
    calc
      L ≤ q := by omega
      _ ≤ p * q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ p by omega)
  obtain ⟨hsmall, hall⟩ := hL (p * q) hLN
  have hoN : o (p * q) ≤ c / 2 :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hsmall)
  have hcoef : ((K : ℝ) + 1) * (1 - c + o (p * q)) ≤ (K : ℝ) - 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hoN (show 0 ≤ (K : ℝ) + 1 by positivity), hKc, hc]
  have h := hall (T 0) (T 1) (subT 0) (subT 1) (sidT (by decide))
    (sidT (by decide)) (c₀.trans c₁.symm) diff
  simp only [c₀, c₁, Nat.cast_add] at h
  have hbound : ((K : ℝ) + 1) * ((q.choose 2 : ℝ) + (q.choose 2 : ℝ)) ≤
      ((K : ℝ) - 1) * (m.choose 2 : ℝ) := calc
    _ ≤ ((K : ℝ) + 1) * ((1 - c + o (p * q)) * (m.choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (((K : ℝ) + 1) * (1 - c + o (p * q))) * (m.choose 2 : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  have choose₂ (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.choose_succ_succ]
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_succ, ih]
      ring
  simp only [choose₂] at hbound
  have hqmr : (q : ℝ) ≤ m := by exact_mod_cast hqm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hstrict : ((K : ℝ) + 1) * ((K : ℝ) + 3) < m := by
    exact_mod_cast lt_of_lt_of_le hlarge hqm
  nlinarith only [hpack, hbound, mul_lt_mul_of_pos_right hstrict hmr,
    mul_nonneg (sub_nonneg.mpr hK₁) hmr.le,
    mul_nonneg (show 0 ≤ (K : ℝ) + 1 by positivity) (sub_nonneg.mpr hqmr)]

end Erdos43
