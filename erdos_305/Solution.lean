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
# Erdős Problem 305

*References:*
- [erdosproblems.com/305](https://www.erdosproblems.com/305)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [BlEr76] Bleicher, M. N. and Erdős, P., *Denominators of unit fractions*. J. Number Th. (1976),
  157-168.
- [Yo88] Yokota, H., *On a problem of Bleicher and Erdős*. J. Number Theory (1988), 198-207.
- [LiSa24] Liu, Y. and Sawhney, M., *On further questions regarding unit fractions*.
  arXiv:2404.07113 (2024).
-/

@[expose] public section

open Filter Real

namespace Erdos305

/--
`D a b` is the minimal value of $n_k$ such that there exist integers $1\leq n_1<\cdots <n_k$ with
$\frac{a}{b}=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$.
-/

noncomputable def D (a b : ℕ) : ℕ :=
  sInf {B | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
    ∑ n ∈ E, (1 : ℚ) / n = a / b}

/-- $D(b)=\max_{1\leq a<b}D(a,b)$. -/
noncomputable def Dmax (b : ℕ) : ℕ := (Finset.Ico 1 b).sup fun a ↦ D a b

/-- Bleicher and Erdős [BlEr76] have shown that $D(b)\ll b(\log b)^2$. -/
theorem erdos_305.variants.bleicher_erdos : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ b : ℕ in atTop, (Dmax b : ℝ) ≤ C * b * (log b) ^ 2 := by
  classical
  let d (i : ℕ) := 2 * i + 1
  have dn (i : ℕ) : 0 < d i := by dsimp [d]; omega
  have dq (i : ℕ) : (0 : ℚ) < d i := by exact_mod_cast dn i
  let P (m : ℕ) (x : ℚ) := ∃ f : ℕ → ℤ,
    (∑ i ∈ Finset.range m, (f i : ℚ) / d i) = x
  have atom (m i : ℕ) (hi : i < m) (c : ℤ) : P m ((c : ℚ) / d i) := by
    refine ⟨fun j => if j = i then c else 0, ?_⟩
    calc
      _ = ((if i = i then c else 0 : ℤ) : ℚ) / d i :=
        Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) (by
          intro j _ hj
          simp [hj])
      _ = _ := by simp
  have subP {m : ℕ} {x y : ℚ} (hx : P m x) (hy : P m y) : P m (x - y) := by
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨fun i => f i - g i, by simp [sub_div, Finset.sum_sub_distrib]⟩
  have mulP {m : ℕ} {x : ℚ} (hx : P m x) (c : ℤ) : P m ((c : ℚ) * x) := by
    obtain ⟨f, rfl⟩ := hx
    exact ⟨fun i => c * f i, by simp [Finset.mul_sum, mul_div_assoc]⟩
  let w : ℕ → ℕ → ℚ := Nat.rec (motive := fun _ => ℕ → ℚ)
    (fun i => 1 / (d i : ℚ))
    (fun s prev i => prev i * (2 * ((s : ℚ) + 1)) / d (i + s + 1))
  have w0 (i : ℕ) : w 0 i = 1 / d i := rfl
  have ws (s i : ℕ) : w (s + 1) i =
      w s i * (2 * ((s : ℚ) + 1)) / d (i + s + 1) := rfl
  have shift (s i : ℕ) : w s (i + 1) = w s i * d i / d (i + s + 1) := by
    induction s with
    | zero => simp [w0, one_div, (dq i).ne']
    | succ s ih =>
      simp only [ws, ih, show i + 1 + s + 1 = i + (s + 1) + 1 by omega]
      ring
  have diff (s i : ℕ) : w (s + 1) i = w s i - w s (i + 1) := by
    rw [ws, shift]
    field_simp [(dq (i + s + 1)).ne'] <;> push_cast [d] <;> ring
  have inP (m s i : ℕ) (hi : i + s < m) : P m (w s i) := by
    induction s generalizing i with
    | zero => simpa [w0] using atom m i (by omega) 1
    | succ s ih => rw [diff]; exact subP (ih i (by omega)) (ih (i + 1) (by omega))
  have small (k s : ℕ) (hs : s ≤ k) : 0 < w s k ∧ (2 : ℚ)^s * w s k ≤ 1 := by
    induction s with
    | zero =>
      rw [w0, pow_zero, one_mul]
      refine ⟨div_pos one_pos (dq k), (div_le_iff₀ (dq k)).2 ?_⟩
      rw [one_mul]
      exact_mod_cast (show 1 ≤ d k by dsimp [d]; omega)
    | succ s ih =>
      obtain ⟨hp, hu⟩ := ih (by omega)
      have hd : 4 * ((s : ℚ) + 1) ≤ d (k + s + 1) := by
        exact_mod_cast (show 4 * (s + 1) ≤ d (k + s + 1) by dsimp [d]; omega)
      have hh : w (s + 1) k ≤ w s k / 2 := by
        rw [ws, div_le_iff₀ (dq _)]
        nlinarith only [mul_le_mul_of_nonneg_left hd hp.le]
      refine ⟨by rw [ws]; exact div_pos (mul_pos hp (by positivity)) (dq _), ?_⟩
      calc
        (2 : ℚ)^(s + 1) * w (s + 1) k ≤ 2^(s + 1) * (w s k / 2) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = 2^s * w s k := by rw [pow_succ]; ring
        _ ≤ 1 := hu
  let mass (E : Finset ℕ) : ℚ := ∑ n ∈ E, (1 : ℚ) / n
  let R (m H : ℕ) (x : ℚ) := ∃ E : Finset ℕ,
    (∀ n ∈ E, 2 ∣ n ∧ ∃ i < m, n ∣ H * d i) ∧ mass E = x
  have scale (E : Finset ℕ) (c : ℕ) (hc : 0 < c) :
      mass (E.image (c * ·)) = mass E / c := by
    dsimp only [mass]
    rw [Finset.sum_image, Finset.sum_div]
    · apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm] <;> simp only [div_eq_mul_inv, mul_comm]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hc h
  have bits (m t : ℕ) (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2^t) :
      R m (2^t) (∑ i ∈ Finset.range m, (f i : ℚ) / ((2 : ℚ)^t * d i)) := by
    induction t generalizing f with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      simp only [mass, Finset.sum_empty]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hz : f i = 0 := by simpa using hf i (Finset.mem_range.mp hi)
      simp [hz]
    | succ t ih =>
      let g (i : ℕ) := if 2^t ≤ f i then f i - 2^t else f i
      obtain ⟨E, hE, eE⟩ := ih g (by
        intro i hi
        have h := hf i hi
        rw [pow_succ] at h
        dsimp only [g]
        split <;> omega)
      let T := ((Finset.range m).filter fun i => 2^t ≤ f i).image d
      have oddT {n : ℕ} (hn : n ∈ T) : ∃ i < m, n = d i := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        exact ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1, rfl⟩
      have dis : Disjoint E T := Finset.disjoint_left.mpr (by
        intro n he ht
        obtain ⟨i, _, rfl⟩ := oddT ht
        obtain ⟨q, hq⟩ := (hE _ he).1
        dsimp only [d] at hq
        omega)
      have eT : mass T = ∑ i ∈ Finset.range m,
          if 2^t ≤ f i then (1 : ℚ) / d i else 0 := by
        dsimp only [T, mass]
        rw [Finset.sum_image, Finset.sum_filter]
        intro i _ j _ hij
        dsimp only [d] at hij
        omega
      refine ⟨(E ∪ T).image (2 * ·), ?_, ?_⟩
      · intro n hn
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
        refine ⟨⟨r, rfl⟩, ?_⟩
        have hr' : ∃ i < m, r ∣ 2^t * d i := by
          rcases Finset.mem_union.mp hr with he | ht
          · exact (hE _ he).2
          · obtain ⟨i, hi, rfl⟩ := oddT ht
            exact ⟨i, hi, 2^t, Nat.mul_comm _ _⟩
        obtain ⟨i, hi, q, hq⟩ := hr'
        refine ⟨i, hi, q, ?_⟩
        calc
          2^(t + 1) * d i = 2 * (2^t * d i) := by rw [pow_succ]; ring
          _ = 2 * r * q := by rw [hq, Nat.mul_assoc]
      · have eU : mass (E ∪ T) = mass E + mass T := Finset.sum_union dis
        rw [scale _ 2 (by decide), eU, eE, eT, ← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : 2^t ≤ f i <;>
          simp [g, h, Nat.cast_sub, pow_succ] <;>
          field_simp [(dq i).ne'] <;> ring
  have pack (m t : ℕ) (x : ℚ) (hm : 0 < m) (hd : 2*m ≤ 2^t)
      (hl : (m : ℚ) ≤ (2 : ℚ)^t * x) (hu : x < 1)
      (hx : P m ((2 : ℚ)^t * x)) : R m (2^t) x := by
    obtain ⟨f, hf⟩ := hx
    let g (i : ℕ) : ℤ := f i % (d i : ℤ)
    let z : ℤ := ∑ i ∈ Finset.range m, f i / (d i : ℤ)
    have g0 (i : ℕ) : 0 ≤ g i := Int.emod_nonneg _ (by exact_mod_cast (dn i).ne')
    have gl (i : ℕ) : g i < (d i : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast dn i)
    have hs : (z : ℚ) + (∑ i ∈ Finset.range m, (g i : ℚ) / d i) = (2 : ℚ)^t*x := by
      dsimp only [z]
      push_cast
      rw [← Finset.sum_add_distrib, ← hf]
      apply Finset.sum_congr rfl
      intro i _
      apply (eq_div_iff (dq i).ne').2
      rw [add_mul, div_mul_cancel₀ _ (dq i).ne']
      have h : f i / (d i : ℤ) * d i + g i = f i := by
        simpa only [g, add_comm, mul_comm] using Int.emod_add_mul_ediv (f i) (d i : ℤ)
      exact_mod_cast h
    have sl : 0 ≤ ∑ i ∈ Finset.range m, (g i : ℚ) / d i :=
      Finset.sum_nonneg fun i _ => div_nonneg (by exact_mod_cast g0 i) (dq i).le
    have su : (∑ i ∈ Finset.range m, (g i : ℚ) / d i) ≤ m := by
      calc
        _ ≤ ∑ _i ∈ Finset.range m, (1 : ℚ) := Finset.sum_le_sum fun i _ =>
          (div_le_iff₀ (dq i)).2 (by rw [one_mul]; exact_mod_cast (gl i).le)
        _ = _ := by simp
    have hzq : (0 : ℚ) ≤ z := by linarith only [hs, hl, su]
    have hz : 0 ≤ z := by exact_mod_cast hzq
    have hlt : (z : ℚ) < (2 : ℚ)^t := by
      linarith only [hs, sl, mul_lt_mul_of_pos_left hu (by positivity : 0 < (2 : ℚ)^t)]
    have hzt : z < ((2^t : ℕ) : ℤ) := by exact_mod_cast hlt
    have liftN (n : ℤ) (hn : 0 ≤ n) : (n.toNat : ℚ) = (n : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun j : ℤ => (j : ℚ)) (Int.toNat_of_nonneg hn)
    let v (i : ℕ) := (g i).toNat + if i = 0 then z.toNat else 0
    have hv (i : ℕ) (hi : i < m) : v i < 2^t := by
      by_cases h : i = 0
      · subst i
        simpa [v, g, d] using (show z.toNat < 2^t by omega)
      · simp only [v, h, if_false, add_zero]
        have hdi : d i ≤ 2^t := (show d i ≤ 2*m by dsimp [d]; omega).trans hd
        have hgi := gl i
        omega
    have hvq (i : ℕ) : (v i : ℚ) / d i =
        (g i : ℚ) / d i + if i = 0 then (z : ℚ) else 0 := by
      by_cases h : i = 0
      · subst i; simp [v, g, d, liftN z hz]
      · simp [v, h, liftN (g i) (g0 i)]
    have vv : (∑ i ∈ Finset.range m, (v i : ℚ) / d i) = (2 : ℚ)^t*x := by
      simp_rw [hvq]
      rw [Finset.sum_add_distrib]
      simpa [Finset.sum_ite_eq', hm, add_comm] using hs
    have heq : (∑ i ∈ Finset.range m, (v i : ℚ) / ((2 : ℚ)^t * d i)) = x := by
      calc
        _ = (∑ i ∈ Finset.range m, (v i : ℚ) / d i) / (2 : ℚ)^t := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by rw [div_div, mul_comm (d i : ℚ)]
        _ = x := by rw [vv]; field_simp
    simpa only [heq] using bits m t v hv
  have near (n : ℕ) (hn : 0 < n) : ∃ t : ℕ, n ≤ 2^t ∧ 2^t < 2*n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · subst n; exact ⟨0, by decide, by decide⟩
      obtain ⟨t, ht, ht'⟩ := ih (by omega)
      by_cases h : n + 1 ≤ 2^t
      · exact ⟨t, h, by omega⟩
      · exact ⟨t + 1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨(24 / log 2)^2, by positivity, Filter.eventually_atTop.2 ⟨8, ?_⟩⟩
  intro b hb
  have hb0 : 0 < b := by omega
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb0
  obtain ⟨k, hk, hk'⟩ := near (4*b) (by omega)
  let m := 2*k + 1
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨t, ht, ht'⟩ := near (4*m) (by omega)
  obtain ⟨u, hu, hu'⟩ := near (4*b*m) (by positivity)
  let g := w k k
  have hg : 0 < g ∧ (2 : ℚ)^k*g ≤ 1 := small k k le_rfl
  have hgP : P m g := inP m k k (by dsimp [m]; omega)
  have hbg : (b : ℚ)*g ≤ 1/4 := by
    have h : (4 : ℚ)*b ≤ 2^k := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_right h hg.1.le, hg.2]
  have size {n H : ℕ} (hH : 0 < H) (h : ∃ i < m, n ∣ H*d i) :
      0 < n ∧ n ≤ H*(2*m) := by
    obtain ⟨i, hi, hd⟩ := h
    have hp := Nat.mul_pos hH (dn i)
    have hn : n ≠ 0 := by
      rintro rfl
      have : H*d i = 0 := by simpa using hd
      omega
    exact ⟨Nat.pos_of_ne_zero hn, (Nat.le_of_dvd hp hd).trans
      (Nat.mul_le_mul_left H (by dsimp [d]; omega))⟩
  have umax (n : ℕ) (h : ∃ i < m, n ∣ 2^u*d i) : 0 < n ∧ n ≤ 16*b*m^2 := by
    obtain ⟨hp, hc⟩ := size (by positivity : 0 < (2 : ℕ)^u) h
    refine ⟨hp, hc.trans ?_⟩
    calc
      2^u*(2*m) ≤ (2*(4*b*m))*(2*m) := Nat.mul_le_mul_right _ hu'.le
      _ = _ := by ring
  have tmax (n : ℕ) (h : ∃ i < m, n ∣ 2^t*d i) :
      0 < b*n ∧ b*n ≤ 16*b*m^2 := by
    obtain ⟨hp, hc⟩ := size (by positivity : 0 < (2 : ℕ)^t) h
    refine ⟨Nat.mul_pos hb0 hp, ?_⟩
    calc
      b*n ≤ b*((2*(4*m))*(2*m)) :=
        Nat.mul_le_mul_left b (hc.trans (Nat.mul_le_mul_right _ ht'.le))
      _ = _ := by ring
  have packU (y : ℚ) (hy : 1/(4*(b : ℚ)) ≤ y) (hy' : y < 1)
      (hyP : P m ((2 : ℚ)^u*y)) : R m (2^u) y := by
    refine pack m u y hm ?_ ?_ hy' hyP
    · exact (Nat.mul_le_mul_right m (by omega : 2 ≤ 4*b)).trans hu
    · have h : (4 : ℚ)*b*m ≤ 2^u := by exact_mod_cast hu
      calc
        (m : ℚ) = (4*(b : ℚ)*m) * (1/(4*(b : ℚ))) := by field_simp [hbq.ne'] <;> ring
        _ ≤ 2^u*y := mul_le_mul h hy (by positivity) (by positivity)
  have bound : Dmax b ≤ 16*b*m^2 := by
    unfold Dmax
    apply Finset.sup_le
    intro a ha
    obtain ⟨ha1, hab⟩ := Finset.mem_Ico.mp ha
    have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha1
    have habq : (a : ℚ) < b := by exact_mod_cast hab
    unfold D
    apply csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩
    suffices h : ∃ E : Finset ℕ, (∀ n ∈ E, 0 < n ∧ n ≤ 16*b*m^2) ∧
        mass E = (a : ℚ)/b by
      obtain ⟨E, hE, hs⟩ := h
      exact ⟨E, fun hz => (Nat.lt_irrefl 0) (hE 0 hz).1, fun n hn => (hE n hn).2, hs⟩
    by_cases hd : ∃ i < m, b ∣ 2^u*d i
    · obtain ⟨i, hi, q, hq⟩ := hd
      have eqQ : (2 : ℚ)^u*d i = (b : ℚ)*q := by exact_mod_cast hq
      have hP : P m ((2 : ℚ)^u*((a : ℚ)/b)) := by
        have he : (2 : ℚ)^u*((a : ℚ)/b) = (((a : ℤ)*q : ℤ) : ℚ)/d i := by
          apply (eq_div_iff (dq i).ne').2
          calc
            _ = ((2 : ℚ)^u*d i)*((a : ℚ)/b) := by ring
            _ = _ := by rw [eqQ]; push_cast; field_simp [hbq.ne'] <;> ring
        rw [he]
        exact atom m i hi _
      obtain ⟨E, hE, hs⟩ := packU ((a : ℚ)/b)
        (by rw [← div_div]; exact div_le_div_of_nonneg_right (by linarith only [haq]) hbq.le)
        ((div_lt_iff₀ hbq).2 (by simpa using habq)) hP
      exact ⟨E, fun n hn => umax n (hE n hn).2, hs⟩
    · let c : ℤ := ⌊((a : ℚ) - 1/2)/(b*g)⌋
      let y : ℚ := (c : ℚ)*g
      let x : ℚ := (a : ℚ) - b*y
      have hp := mul_pos hbq hg.1
      have hc₁ : (c : ℚ) ≤ ((a : ℚ) - 1/2)/(b*g) := Int.floor_le _
      have hc₂ : ((a : ℚ) - 1/2)/(b*g) < (c : ℚ) + 1 := Int.lt_floor_add_one _
      have hx₁ : (1 : ℚ)/2 ≤ x := by
        dsimp only [x, y]
        nlinarith only [(le_div_iff₀ hp).1 hc₁]
      have hx₂ : x < 3/4 := by
        dsimp only [x, y]
        nlinarith only [(div_lt_iff₀ hp).1 hc₂, hbg]
      have py : P m y := mulP hgP c
      have pa : P m (a : ℚ) := by simpa [d] using atom m 0 hm (a : ℤ)
      have pby : P m ((b : ℚ)*y) := by simpa using mulP py (b : ℤ)
      have px : P m x := subP pa pby
      have htq : (4 : ℚ)*m ≤ 2^t := by exact_mod_cast ht
      have hxl : (m : ℚ) ≤ (2 : ℚ)^t*x := by
        calc
          (m : ℚ) ≤ (4*m)*(1/2 : ℚ) := by linarith [show (0 : ℚ) ≤ m by positivity]
          _ ≤ _ := mul_le_mul htq hx₁ (by norm_num) (by positivity)
      obtain ⟨F, hF, sF⟩ := pack m t x hm (by omega) hxl (by linarith only [hx₂])
        (by simpa using mulP px ((2 : ℤ)^t))
      have ey : y = ((a : ℚ) - x)/b := (eq_div_iff hbq.ne').2 (by dsimp only [x]; ring)
      obtain ⟨E, hE, sE⟩ := packU y
        (by rw [ey, ← div_div]; exact div_le_div_of_nonneg_right (by linarith only [haq, hx₂]) hbq.le)
        (by rw [ey, div_lt_iff₀ hbq]; linarith only [habq, hx₁])
        (by simpa using mulP py ((2 : ℤ)^u))
      have dis : Disjoint E (F.image (b * ·)) := Finset.disjoint_left.mpr (by
        intro n he hf
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hf
        obtain ⟨i, hi, hh⟩ := (hE _ he).2
        exact hd ⟨i, hi, dvd_trans (show b ∣ b*r from ⟨r, rfl⟩) hh⟩)
      refine ⟨E ∪ F.image (b * ·), ?_, ?_⟩
      · intro n hn
        rcases Finset.mem_union.mp hn with he | hf
        · exact umax n (hE n he).2
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hf
          exact tmax r (hF r hr).2
      · have eU : mass (E ∪ F.image (b * ·)) = mass E + mass (F.image (b * ·)) :=
          Finset.sum_union dis
        rw [eU, sE, scale F b hb0, sF]
        dsimp only [x]
        field_simp [hbq.ne'] <;> ring
  have hk0 : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, pow_zero] at hk
    omega
  have hkl : (k : ℝ)*log 2 ≤ 2*log b := by
    have hh : (2 : ℝ)^k ≤ (b : ℝ)^2 := by
      exact_mod_cast hk'.le.trans (show 2*(4*b) ≤ b^2 by
        simpa [pow_two, ← Nat.mul_assoc] using Nat.mul_le_mul_right b hb)
    simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < (2 : ℝ)^k) hh
  have hm3 : (m : ℝ) ≤ 3*k := by exact_mod_cast (show m ≤ 3*k by dsimp [m]; omega)
  have hml : (4 : ℝ)*m ≤ (24/log 2)*log b := by
    calc
      (4 : ℝ)*m ≤ 12*((2*log b)/log 2) := by linarith only [hm3, (le_div_iff₀ lp).2 hkl]
      _ = _ := by ring
  calc
    (Dmax b : ℝ) ≤ ((16*b*m^2 : ℕ) : ℝ) := by exact_mod_cast bound
    _ = (b : ℝ)*(4*(m : ℝ))^2 := by push_cast; ring
    _ ≤ (b : ℝ)*((24/log 2)*log b)^2 := by gcongr
    _ = _ := by ring

end Erdos305
