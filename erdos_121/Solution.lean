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
# Erdős Problem 121

*References:*
- [erdosproblems.com/121](https://www.erdosproblems.com/121)
- [Er94b] Erdős, Paul, *Some problems in number theory, combinatorics and combinatorial geometry*.
  Math. Pannon. (1994), 261-269.
- [Er97] Erdős, Paul, *Problems in number theory*. New Zealand J. Math. (1997), 155-160.
- [Er97e] Erdős, Paul, *Some of my favourite unsolved problems*. Math. Japon. (1997), 527-537.
- [Er98] Erdős, Paul, *Some of my new and almost new problems and results in combinatorial number
  theory*. Number theory (Eger, 1996) (1998), 169-180.
- [ESS95] Erdős, P. and Sárközy, A. and Sós, V. T., *On product representations of powers. I*.
  European J. Combin. (1995), 567-588.
- [Er38] P. Erdős, *On sequences of integers no one of which divides the product of two others
  and on related problems*. Tomsk. Gos. Univ. Ucen Zap. (1938), 74-82.
- [Ta24] Tao, T., *On product representations of squares*. arXiv:2405.11610 (2024).
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos121

/-- $F_k(N)$ is the size of the largest $A\subseteq \{1,\ldots,N\}$ such that the product of no
$k$ many distinct elements of $A$ is a square. -/

noncomputable def F (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}

/-- Erdős, Sós, and Sárközy [ESS95] proved $F_3(N) = (1-o(1))N$. -/
theorem erdos_121.variants.three : (fun N : ℕ => (F 3 N : ℝ)) ~[atTop] fun N : ℕ => (N : ℝ) := by
  classical
  let I (n : ℕ) := Finset.Icc 1 n
  let w (p : ℕ) := 1 / (p : ℝ)
  let z (p a : ℕ) : ℝ := if p ∣ a then 1 else 0
  have ic (n : ℕ) : (I n).card = n := by simp [I, Nat.card_Icc]
  have mc (n p : ℕ) (hp : 0 < p) : ((I n).filter (p ∣ ·)).card = n / p := by
    have e : (I n).filter (p ∣ ·) = (I (n / p)).image (p * ·) := by
      ext a
      simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hn⟩, k, rfl⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hp).2 (by simpa [Nat.mul_comm] using hn)⟩, rfl⟩
        by_contra! h
        have hk : k = 0 := by omega
        simp [hk] at ha
      · rintro ⟨k, ⟨hk, hn⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hp hk, by simpa [Nat.mul_comm] using
          (Nat.le_div_iff_mul_le hp).1 hn⟩, ⟨k, rfl⟩⟩
    rw [e, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h), ic]
  have zc (n p : ℕ) : ∑ a ∈ I n, z p a = (((I n).filter (p ∣ ·)).card : ℝ) := by
    calc
      _ = ∑ a ∈ (I n).filter (p ∣ ·), (1 : ℝ) := by
        simp only [z, Finset.sum_filter]
      _ = _ := by simp [nsmul_eq_mul]
  have av (n p : ℕ) (hp : 0 < p) :
      (∑ a ∈ I n, z p a) ≤ n * w p ∧ n * w p ≤ (∑ a ∈ I n, z p a) + 1 := by
    simp only [zc, mc n p hp, w, mul_one_div]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    constructor
    · apply (le_div_iff₀ hp').2
      exact_mod_cast Nat.div_mul_le_self n p
    · apply (div_le_iff₀ hp').2
      have h : n ≤ (n / p + 1) * p := by
        nlinarith only [Nat.mod_add_div n p, Nat.mod_lt n hp]
      exact_mod_cast h
  have selfle (n : ℕ) : n ≤ n ^ 2 := by
    cases n with
    | zero => decide
    | succ n =>
      change n + 1 ≤ (n + 1) ^ 2
      nlinarith only [Nat.zero_le n, Nat.zero_le (n * n)]
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_gt (max (1 : ℝ) (3 / ε))
  have htR : (0 : ℝ) < t := lt_trans zero_lt_one ((le_max_left _ _).trans_lt ht)
  have ht0 : 0 < t := by exact_mod_cast htR
  have htε : (3 : ℝ) ≤ ε * t := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right (1 : ℝ) _).trans_lt ht)
    linarith
  obtain ⟨s, hs⟩ : ∃ s : Finset Nat.Primes,
      32 * (t : ℝ) * (1 + 4 * (t : ℝ) ^ 4) + (∑ p ∈ Finset.range (t + 1), w p) <
        ∑ p ∈ s, w p := by
    by_contra! h
    have hsumm : Summable (fun p : Nat.Primes => 1 / ((p : ℕ) : ℝ)) :=
      summable_of_sum_le (fun _ => by positivity) h
    exact Nat.Primes.not_summable_one_div (by simpa [one_div] using hsumm)
  let Q := s.map (Function.Embedding.subtype Nat.Prime)
  let P := Q.filter (t < ·)
  let M := ∑ p ∈ P, w p
  let W (a : ℕ) := ∑ p ∈ P, z p a
  have prime {p : ℕ} (hp : p ∈ P) : p.Prime := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hp).1
    exact q.property
  have big : 32 * (t : ℝ) * (1 + 4 * (t : ℝ) ^ 4) < M := by
    have e : M + (∑ p ∈ Q.filter (fun p => ¬ t < p), w p) = ∑ p ∈ Q, w p :=
      Finset.sum_filter_add_sum_filter_not Q (t < ·) w
    have hsmall : (∑ p ∈ Q.filter (fun p => ¬ t < p), w p) ≤
        ∑ p ∈ Finset.range (t + 1), w p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have := (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      · intro p _ _
        dsimp [w]
        positivity
    have hQ : (∑ p ∈ Q, w p) = ∑ p ∈ s, w p := by
      let s' : Finset {p : ℕ // Nat.Prime p} := s
      change (∑ p ∈ s'.map (Function.Embedding.subtype Nat.Prime), w p) =
        ∑ p ∈ s', w (p : ℕ)
      erw [Finset.sum_map] <;> rfl
    linarith only [hs, e, hsmall, hQ]
  have hM : 0 < M := lt_of_le_of_lt (by positivity) big
  let bad (l : ℕ) := (I l).filter fun a => M / 4 ≤ |W a - M|
  have bad_est (l : ℕ) (hl : 2 * P.card ≤ l) : ((bad l).card : ℝ) * M ≤ 32 * l := by
    have mean : (l : ℝ) * M ≤ (∑ a ∈ I l, W a) + P.card := by
      calc
        _ = ∑ p ∈ P, (l : ℝ) * w p := by simp only [M, Finset.mul_sum]
        _ ≤ ∑ p ∈ P, ((∑ a ∈ I l, z p a) + 1) :=
          Finset.sum_le_sum fun p hp => (av l p (prime hp).pos).2
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]; simp [W]
    have cross (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
        (∑ a ∈ I l, z p a * z q a) ≤
          (l : ℝ) * w p * w q + (if q = p then l * w p else 0) := by
      by_cases he : q = p
      · subst q
        have hn : 0 ≤ (l : ℝ) * w p * w p := by dsimp [w]; positivity
        calc
          _ = ∑ a ∈ I l, z p a := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases h : p ∣ a <;> simp [z, h]
          _ ≤ (l : ℝ) * w p := (av l p (prime hp).pos).1
          _ ≤ (l : ℝ) * w p * w p + (l : ℝ) * w p := le_add_of_nonneg_left hn
          _ = _ := by simp
      · have hpq : p ≠ q := fun h => he h.symm
        have hc := (Nat.coprime_primes (prime hp) (prime hq)).2 hpq
        have hz (a : ℕ) : z p a * z q a = z (p * q) a := by
          have hd : p * q ∣ a ↔ p ∣ a ∧ q ∣ a :=
            ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
              fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
          by_cases h : p ∣ a <;> by_cases k : q ∣ a <;> simp [z, hd, h, k]
        rw [if_neg he, add_zero]
        calc
          _ = ∑ a ∈ I l, z (p * q) a := Finset.sum_congr rfl fun a _ => hz a
          _ ≤ (l : ℝ) * w (p * q) :=
            (av l (p * q) (Nat.mul_pos (prime hp).pos (prime hq).pos)).1
          _ = (l : ℝ) * w p * w q := by
            have hp' : (0 : ℝ) < p := by exact_mod_cast (prime hp).pos
            have hq' : (0 : ℝ) < q := by exact_mod_cast (prime hq).pos
            simp only [w, Nat.cast_mul]
            field_simp [ne_of_gt hp', ne_of_gt hq'] <;> ring
    have second : (∑ a ∈ I l, W a ^ 2) ≤ l * M ^ 2 + l * M := by
      calc
        _ = ∑ p ∈ P, ∑ q ∈ P, ∑ a ∈ I l, z p a * z q a := by
          simp only [W, pow_two, Finset.sum_mul]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((l : ℝ) * w p * w q +
            (if q = p then l * w p else 0)) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => cross p q hp hq
        _ = ∑ p ∈ P, ((l : ℝ) * w p * M + l * w p) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [M, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, M]
          ring
    have var : (∑ a ∈ I l, (W a - M) ^ 2) ≤ 2 * (l : ℝ) * M := by
      have expand (a : ℕ) : (W a - M) ^ 2 = W a ^ 2 + M ^ 2 - W a * (2 * M) := by ring
      simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul, ic]
      have hl' : 2 * (P.card : ℝ) ≤ l := by exact_mod_cast hl
      nlinarith only [second, mul_le_mul_of_nonneg_right mean (by positivity : 0 ≤ 2 * M),
        mul_le_mul_of_nonneg_right hl' hM.le]
    have lower : ((bad l).card : ℝ) * (M / 4) ^ 2 ≤ ∑ a ∈ I l, (W a - M) ^ 2 := calc
      _ = ∑ a ∈ bad l, (M / 4) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ bad l, (W a - M) ^ 2 := Finset.sum_le_sum fun a ha => by
        simpa only [sq_abs] using
          pow_le_pow_left₀ (by positivity : 0 ≤ M / 4) (Finset.mem_filter.mp ha).2 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
    by_contra! h
    nlinarith only [lower, var, mul_pos (sub_pos.mpr h) hM]
  filter_upwards [eventually_ge_atTop ((2 * P.card + 1) ^ 2)] with N hN
  let r := N.sqrt + 1
  let L := t ^ 2 * r
  have hn := (selfle (2 * P.card + 1)).trans hN
  have hr : N ≤ r ^ 2 := by dsimp [r]; nlinarith only [Nat.lt_succ_sqrt N]
  have hr' : r ^ 2 ≤ 4 * N := by
    dsimp [r]
    nlinarith only [selfle N.sqrt, Nat.sqrt_le N, show 1 ≤ N by omega]
  have hL : L ^ 2 ≤ 4 * t ^ 4 * N := calc
    _ = t ^ 4 * r ^ 2 := by dsimp [L]; ring
    _ ≤ t ^ 4 * (4 * N) := Nat.mul_le_mul_left _ hr'
    _ = _ := by ring
  have hL' : 2 * P.card ≤ L := by
    have h : 2 * P.card ≤ r := by
      by_contra! h
      nlinarith only [hr, hN, Nat.pow_le_pow_left h.le 2, Nat.zero_le P.card]
    exact h.trans (by simpa [L] using Nat.mul_le_mul_right r (le_trans ht0 (selfle t)))
  let sqBad := (Finset.range N).biUnion fun i => (I N).filter ((t + i + 1) ^ 2 ∣ ·)
  have sqEst : (sqBad.card : ℝ) ≤ (N : ℝ) / t := by
    have step (x : ℝ) (hx : 0 < x) : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
      have hy : 0 < x + 1 := by linarith
      field_simp [hx, hy] <;> nlinarith
    have tel (m : ℕ) : (∑ i ∈ Finset.range m, 1 / ((t : ℝ) + i + 1) ^ 2) ≤
        1 / (t : ℝ) - 1 / ((t : ℝ) + m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
        linarith only [ih, step ((t : ℝ) + m) (by positivity)]
    calc
      _ ≤ ∑ i ∈ Finset.range N, (((I N).filter ((t + i + 1) ^ 2 ∣ ·)).card : ℝ) := by
        exact_mod_cast (show sqBad.card ≤
          ∑ i ∈ Finset.range N, ((I N).filter ((t + i + 1) ^ 2 ∣ ·)).card
          from Finset.card_biUnion_le)
      _ ≤ ∑ i ∈ Finset.range N, (N : ℝ) * (1 / ((t : ℝ) + i + 1) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        have hd : 0 < (t + i + 1) ^ 2 := by positivity
        have hdR : 0 < ((t : ℝ) + i + 1) ^ 2 := by positivity
        rw [mc N _ hd, mul_one_div]
        apply (le_div_iff₀ hdR).2
        exact_mod_cast Nat.div_mul_le_self N ((t + i + 1) ^ 2)
      _ ≤ (N : ℝ) * (1 / t) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((tel N).trans (sub_le_self _ (by positivity))) (by positivity)
      _ = _ := by rw [mul_one_div]
  let products := ((bad L).product (I L)).image fun xy => xy.1 * xy.2
  let E := I (N / t) ∪ sqBad ∪ bad N ∪ products
  let A := I N \ E
  have parts {a : ℕ} (h : a ∈ A) :
      a ∈ I N ∧ a ∉ I (N / t) ∧ a ∉ sqBad ∧ a ∉ bad N ∧ a ∉ products := by
    simpa [A, E, not_or, and_assoc] using h
  have interval {a : ℕ} (h : a ∈ A) : 1 ≤ a ∧ a ≤ N := Finset.mem_Icc.mp (parts h).1
  have size {a : ℕ} (ha : a ∈ A) : N ≤ a * t ^ 2 := by
    have h : N / t < a := by
      by_contra! h
      exact (parts ha).2.1 (Finset.mem_Icc.mpr ⟨(interval ha).1, h⟩)
    have h' : N < a * t := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul ht0).mp h
    exact h'.le.trans (Nat.mul_le_mul_left a (selfle t))
  have clean {a : ℕ} (ha : a ∈ A) (k : ℕ) (hk : k ^ 2 ∣ a) : k ≤ t := by
    by_contra! h
    have hkN := (selfle k).trans ((Nat.le_of_dvd (interval ha).1 hk).trans (interval ha).2)
    have hi : k - (t + 1) < N := by omega
    have he : t + (k - (t + 1)) + 1 = k := by omega
    exact (parts ha).2.2.1 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hi,
      Finset.mem_filter.mpr ⟨(parts ha).1, by simpa only [he] using hk⟩⟩)
  have incompatible {a x y : ℕ} (ha : a ∈ A) (e : a = x * y)
      (hx : x ∈ I L) (hy : y ∈ I L) : False := by
    have addW : W a = W x + W y := by
      simp only [W, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p ∣ x
      · have h' : ¬ p ∣ y := by
          intro k
          have hd : p ^ 2 ∣ a := by rw [e, pow_two]; exact mul_dvd_mul h k
          exact (not_lt_of_ge (clean ha p hd)) (Finset.mem_filter.mp hp).2
        simp [z, e, (prime hp).dvd_mul, h, h']
      · simp [z, e, (prime hp).dvd_mul, h]
    have good {i j : ℕ} (he : a = i * j) (hj : j ∈ I L) : i ∉ bad L :=
      fun hi => (parts ha).2.2.2.2 (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, he.symm⟩)
    have typical {i n : ℕ} (hi : i ∈ I n) (h : i ∉ bad n) : |W i - M| < M / 4 :=
      lt_of_not_ge fun k => h (Finset.mem_filter.mpr ⟨hi, k⟩)
    linarith only [addW, hM, (abs_lt.mp (typical hx (good e hy))).1,
      (abs_lt.mp (typical hy (good (e.trans (Nat.mul_comm x y)) hx))).1,
      (abs_lt.mp (typical (parts ha).1 (parts ha).2.2.2.1)).2]
  have denom {j d : ℕ} (hd : 0 < d) (h : j ∣ d * d) :
      ∃ u k : ℕ, 0 < u ∧ k ^ 2 ∣ j ∧ j * u = d * k := by
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    obtain ⟨u, hu⟩ := Nat.lcm_dvd hx hy
    refine ⟨u, x.gcd y, ?_, ?_, ?_⟩
    · by_contra! h
      have hz : u = 0 := by omega
      simp [hu, hz] at hd
    · simpa only [pow_two] using mul_dvd_mul (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    · calc
        x * y * u = (x.gcd y * x.lcm y) * u := by rw [Nat.gcd_mul_lcm]
        _ = d * x.gcd y := by rw [hu]; ring
  have noTriple {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
      ¬ IsSquare (a * b * c) := by
    rintro ⟨d, hd⟩
    have hd2 : d * d = a * b * c := by simpa [pow_two] using hd.symm
    have hdpos : 0 < d := by
      have h : 0 < d * d := hd2.symm ▸
        Nat.mul_pos (Nat.mul_pos (interval ha).1 (interval hb).1) (interval hc).1
      by_contra! hn
      have hz : d = 0 := by omega
      simp [hz] at h
    have piece (j i : ℕ) (hj : j ∈ A) (hi : i ≤ N) (he : d * d = a * j * i) :
        ∃ u k : ℕ, 0 < u ∧ u ≤ L ∧ j * u = d * k := by
      have hjd : j ∣ d * d := ⟨a * i, by rw [he]; ring⟩
      obtain ⟨u, k, hu, hk, eu⟩ := denom hdpos hjd
      refine ⟨u, k, hu, ?_, eu⟩
      have iden : j * u ^ 2 = a * i * k ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left (interval hj).1
        calc
          j * (j * u ^ 2) = (j * u) ^ 2 := by ring
          _ = d * d * k ^ 2 := by rw [eu]; ring
          _ = j * (a * i * k ^ 2) := by rw [he]; ring
      have bound : j * u ^ 2 ≤ j * L ^ 2 := calc
        _ = a * i * k ^ 2 := iden
        _ ≤ r ^ 2 * (j * t ^ 2) * t ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul ((interval ha).2.trans hr) (hi.trans (size hj)))
            (Nat.pow_le_pow_left (clean hj k hk) 2)
        _ = _ := by dsimp [L]; ring
      by_contra! h
      have hlt : j * L ^ 2 < j * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide)) (interval hj).1
      omega
    obtain ⟨u, k, hu, huL, eu⟩ := piece b c hb (interval hc).2 hd2
    obtain ⟨v, j, hv, hvL, ev⟩ := piece c b hc (interval hb).2 (by rw [hd2]; ring)
    have hav : a ∣ u * v := by
      refine ⟨k * j, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (interval hb).1 (interval hc).1) ?_⟩
      calc
        b * c * (u * v) = (b * u) * (c * v) := by ring
        _ = d * d * (k * j) := by rw [eu, ev]; ring
        _ = b * c * (a * (k * j)) := by rw [hd2]; ring
    obtain ⟨x, y, hx, hy, e⟩ := exists_dvd_and_dvd_of_dvd_mul hav
    exact incompatible ha (show a = x * y by omega)
      (Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hx hu, (Nat.le_of_dvd hu hx).trans huL⟩)
      (Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hy hv, (Nat.le_of_dvd hv hy).trans hvL⟩)
  let fam : Set ℕ := {m | ∃ B : Finset ℕ, B ⊆ I N ∧
    (∀ S ⊆ B, S.card = 3 → ¬ IsSquare (∏ n ∈ S, n)) ∧ B.card = m}
  have hm : A.card ∈ fam := by
    refine ⟨A, fun _ h => (parts h).1, ?_, rfl⟩
    intro S hS hcard hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    exact noTriple (a := a) (b := b) (c := c) (hS (by simp)) (hS (by simp)) (hS (by simp))
      (by simpa [hab, hac, hbc, mul_assoc] using hs)
  have ub : ∀ m ∈ fam, m ≤ N := by
    rintro m ⟨B, hB, _, rfl⟩
    simpa only [ic] using Finset.card_le_card hB
  have lo : A.card ≤ F 3 N := le_csSup (s := fam) ⟨N, ub⟩ hm
  have up : F 3 N ≤ N := csSup_le (s := fam) ⟨_, hm⟩ ub
  have cover : N ≤ A.card + E.card := calc
    N = (I N).card := (ic N).symm
    _ ≤ (A ∪ E).card := Finset.card_le_card fun a ha => by
      by_cases h : a ∈ E
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
    _ ≤ _ := Finset.card_union_le _ _
  have prodEst : products.card ≤ (bad L).card * L := calc
    _ ≤ ((bad L).product (I L)).card := Finset.card_image_le
    _ = _ := by
      change ((bad L) ×ˢ (I L)).card = (bad L).card * L
      rw [Finset.card_product, ic]
  have total : N ≤ F 3 N + N / t + sqBad.card + (bad N).card + (bad L).card * L := by
    have h₁ := Finset.card_union_le (I (N / t)) sqBad
    have h₂ := Finset.card_union_le (I (N / t) ∪ sqBad) (bad N)
    have h₃ := Finset.card_union_le (I (N / t) ∪ sqBad ∪ bad N) products
    rw [ic] at h₁
    dsimp only [E] at cover
    omega
  have totalR : (N : ℝ) ≤ (F 3 N : ℝ) + ((N / t : ℕ) : ℝ) + sqBad.card +
      (bad N).card + (bad L).card * (L : ℝ) := by exact_mod_cast total
  have err : (((bad N).card : ℝ) + (bad L).card * (L : ℝ)) * t ≤ N := by
    have hLR : (L : ℝ) ^ 2 ≤ 4 * (t : ℝ) ^ 4 * N := by exact_mod_cast hL
    have h : (((bad N).card : ℝ) + (bad L).card * (L : ℝ)) * M ≤
        32 * (1 + 4 * (t : ℝ) ^ 4) * N := by
      nlinarith only [bad_est N (by omega), hLR,
        mul_le_mul_of_nonneg_right (bad_est L hL') (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    by_contra! he
    nlinarith only [mul_pos (sub_pos.mpr he) hM, mul_le_mul_of_nonneg_right h htR.le,
      mul_le_mul_of_nonneg_right big.le (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have divEst : ((N / t : ℕ) : ℝ) * t ≤ N := by exact_mod_cast Nat.div_mul_le_self N t
  have upR : (F 3 N : ℝ) ≤ N := by exact_mod_cast up
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have scaled : ((N : ℝ) - (F 3 N : ℝ)) * t ≤ (ε * (N : ℝ)) * t := calc
    _ ≤ 3 * (N : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_right totalR htR.le, divEst,
        (le_div_iff₀ htR).mp sqEst, err]
    _ ≤ (ε * (t : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_right htε hNR
    _ = _ := by ring
  have hclose : (N : ℝ) - (F 3 N : ℝ) ≤ ε * N :=
    le_of_not_gt fun h => (not_lt_of_ge scaled) (mul_lt_mul_of_pos_right h htR)
  change ‖(F 3 N : ℝ) - N‖ ≤ ε * ‖(N : ℝ)‖
  simpa only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr upR), neg_sub,
    abs_of_nonneg hNR] using hclose

end Erdos121
