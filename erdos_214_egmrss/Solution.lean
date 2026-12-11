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
# Erdos Problem 214: EGMRSS Bounds 3 <= k <= 10^12 (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/214.lean`
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped Congruent EuclideanGeometry

namespace Erdos214

/-- Colouring the points of `S` blue and the points of `Sᶜ` red gives a red/blue colouring of
$\mathbb{R}^2$; it is unit-distance-avoiding if no two blue points are distance $1$ apart. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- Any unit-distance-avoiding colouring contains a congruent red copy of every set of `n`
points. -/
def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S → ∀ K : Fin n → ℝ², Function.Injective K →
    ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

/-- The largest integer `k` such that any unit-distance-avoiding colouring contains a congruent
red copy of every set of `k` points. -/
noncomputable def k : ℕ := sSup {n | HasRedCopies n}

/--
Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus [EGMRSS75] had earlier showed that
$3\leq k\leq 10^{12}$.
-/
theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  classical
  let pt (x y : ℝ) : ℝ² := !₂[x, y]
  have ds (x y : ℝ²) :
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.norm_eq_abs, sq_abs] <;>
      exact Real.sq_sqrt (by positivity)
  have cong {n : ℕ} (p q : Fin n → ℝ²) :
      (p ≅ q) ↔ ∀ i j, dist (p i) (p j) = dist (q i) (q j) := by
    first | rfl | apply congruent_iff_dist_eq
  have lower : HasRedCopies 3 := by
    intro S hS K _
    by_contra hn
    have cover (t : ℝ²) : ∃ i, K i + t ∈ S := by
      by_contra! ht
      exact hn ⟨fun i => K i + t, ht, (cong _ _).2 (by simp [dist_eq_norm])⟩
    choose col hc using cover
    have edge {x y : ℝ²} (h : dist x y = 1) : col x ≠ col y := by
      intro e
      have hy := hc y
      rw [← e] at hy
      exact hS _ (hc x) _ hy (by simpa [dist_eq_norm] using h)
    have unitDist {a b c d : ℝ} (h : (a - c) ^ 2 + (b - d) ^ 2 = 1) :
        dist (pt a b) (pt c d) = 1 := by
      have hs : dist (pt a b) (pt c d) ^ 2 = 1 := (ds (pt a b) (pt c d)).trans h
      nlinarith only [hs, show 0 ≤ dist (pt a b) (pt c d) from dist_nonneg]
    have diamond : ∀ l r x y : Fin 3,
        l ≠ r → l ≠ x → r ≠ x → l ≠ y → r ≠ y → x = y := by decide
    let a := Real.sqrt 3
    let b := Real.sqrt 11
    have ha : a ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hb : b ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    have rod (u w : ℝ) (h : u ^ 2 + w ^ 2 = 1) :
        col (pt 0 0) = col (pt (a * u) (a * w)) := by
      apply diamond (col (pt ((a*u-w)/2) ((a*w+u)/2)))
        (col (pt ((a*u+w)/2) ((a*w-u)/2)))
      all_goals apply edge <;> apply unitDist
      · linear_combination h
      all_goals linear_combination ((a ^ 2 + 1) / 4) * h + (1 / 4 : ℝ) * ha
    have h₁ := rod 1 0 (by norm_num)
    have h₂ := rod (5/6) (b/6) (by linear_combination (1 / 36 : ℝ) * hb)
    refine edge ?_ (h₁.symm.trans h₂)
    apply unitDist
    linear_combination (a ^ 2 / 36) * hb + (1 / 3 : ℝ) * ha
  have coord (x y : ℝ²) (i : Fin 2) : |x i - y i| ≤ dist x y := by
    apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs, ds]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  let center (i j : ℤ) := pt (4 * (i : ℝ)) (4 * (j : ℝ))
  let S : Set ℝ² := {x | ∃ i j : ℤ, dist x (center i j) ≤ 1/4}
  have index_eq {i j : ℤ} (h : |4 * (i : ℝ) - 4 * (j : ℝ)| ≤ 2) : i = j := by
    have hl : (-2 : ℤ) ≤ 4*i - 4*j := by exact_mod_cast (abs_le.mp h).1
    have hu : 4*i - 4*j ≤ 2 := by exact_mod_cast (abs_le.mp h).2
    omega
  have avoid : UnitDistanceAvoiding S := by
    rintro x ⟨i, j, hx⟩ y ⟨u, v, hy⟩ hxy
    have h : dist (center i j) (center u v) ≤ 2 := by
      linarith only [hx, hy, hxy, dist_comm (center i j) x,
        dist_triangle (center i j) x (center u v), dist_triangle x y (center u v)]
    have ei : i = u := index_eq ((coord (center i j) (center u v) 0).trans h)
    have ej : j = v := index_eq ((coord (center i j) (center u v) 1).trans h)
    subst u
    subst v
    linarith only [hx, hy, hxy, dist_comm (center i j) y, dist_triangle x (center i j) y]
  have nearby (x : ℝ²) : ∃ i j : ℤ, dist (center i j) x ≤ 6 := by
    have h (t : ℝ) : (t - 4 * (⌊t/4⌋ : ℝ)) ^ 2 ≤ 4 ^ 2 := by
      apply sq_le_sq' <;> linarith only [Int.floor_le (t/4), Int.lt_floor_add_one (t/4)]
    refine ⟨⌊x 0 / 4⌋, ⌊x 1 / 4⌋, ?_⟩
    rw [dist_comm]
    apply (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 6)).mp
    rw [ds]
    change (x 0 - 4 * (⌊x 0 / 4⌋ : ℝ)) ^ 2 + (x 1 - 4 * (⌊x 1 / 4⌋ : ℝ)) ^ 2 ≤ 6 ^ 2
    linarith only [h (x 0), h (x 1)]
  have packing {n : ℕ} (f : Fin n → ℝ²) (o : ℝ²) (near : ∀ i, dist (f i) o ≤ 6)
      (apart : ∀ i j, i ≠ j → 1/4 < dist (f i) (f j)) : n ≤ 10 ^ 12 := by
    let bin (z : ℝ) := ⌊8 * (z + 6)⌋₊
    have bounds (z : ℝ) (hz : |z| ≤ 6) :
        (bin z : ℝ) ≤ 8 * (z + 6) ∧ 8 * (z + 6) < (bin z : ℝ) + 1 := by
      refine ⟨Nat.floor_le ?_, ?_⟩
      · linarith only [(abs_le.mp hz).1]
      · simpa [bin] using Nat.lt_floor_add_one (8 * (z + 6))
    have small {z : ℝ} (hz : |z| ≤ 6) : bin z < 100 := by
      have h : (bin z : ℝ) < 100 := by linarith only [(bounds z hz).1, (abs_le.mp hz).2]
      exact_mod_cast h
    have same {x y : ℝ} (hx : |x| ≤ 6) (hy : |y| ≤ 6) (e : bin x = bin y) :
        (x - y) ^ 2 ≤ (1/8 : ℝ) ^ 2 := by
      have he : (bin x : ℝ) = (bin y : ℝ) := by rw [e]
      apply sq_le_sq' <;>
        linarith only [he, (bounds x hx).1, (bounds x hx).2, (bounds y hy).1, (bounds y hy).2]
    have hc (i : Fin n) (j : Fin 2) : |f i j - o j| ≤ 6 := (coord (f i) o j).trans (near i)
    let code (i : Fin n) (j : Fin 2) : Fin 100 := ⟨bin (f i j - o j), small (hc i j)⟩
    have inj : Function.Injective code := by
      intro i j h
      by_contra hij
      have hh (r : Fin 2) : ((f i r - o r) - (f j r - o r)) ^ 2 ≤ (1/8 : ℝ) ^ 2 :=
        same (hc i r) (hc j r) (congrArg Fin.val (congrFun h r))
      have hd : (1/4 : ℝ) ^ 2 < dist (f i) (f j) ^ 2 :=
        (sq_lt_sq₀ (by norm_num) dist_nonneg).2 (apart i j hij)
      nlinarith only [hd, ds (f i) (f j), hh 0, hh 1]
    have h : n ≤ 100 ^ 2 := by
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj
    exact h.trans (by decide)
  have upper (n : ℕ) (H : HasRedCopies n) : n ≤ 10 ^ 12 := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      let Good (m : ℕ) : Prop := ∃ f : Fin (n+1) → ℝ², Function.Injective f ∧
        (∀ i : Fin (n+1), i.val ≤ m → dist (f i) (f 0) ≤ 6) ∧
        ∀ i j : Fin (n+1), i.val ≤ m → j.val ≤ m → i ≠ j → 1/4 < dist (f i) (f j)
      have build (m : ℕ) (hm : m ≤ n) : Good m := by
        induction m with
        | zero =>
          refine ⟨fun i => pt (i.val : ℝ) 0, ?_, ?_, ?_⟩
          · intro i j e
            apply Fin.ext
            exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) from congrArg (fun x : ℝ² => x 0) e)
          · intro i hi
            have e : i = 0 := Fin.ext (by simpa using (show i.val = 0 by omega))
            norm_num [e]
          · intro i j hi hj hij
            exact (hij (Fin.ext (by omega))).elim
        | succ m ih =>
          obtain ⟨f, hf, hr, hd⟩ := ih (by omega)
          obtain ⟨p, hred, hcong⟩ := H S avoid f hf
          have d := (cong p f).1 hcong
          have hp : Function.Injective p := by
            intro i j e
            apply hf
            apply dist_eq_zero.mp
            rw [← d i j, e, dist_self]
          obtain ⟨a, b, hab⟩ := nearby (p 0)
          let j : Fin (n+1) := ⟨m+1, by omega⟩
          let g (i : Fin (n+1)) := if i = j then center a b else p i
          have h0 : (0 : Fin (n+1)) ≠ j := by
            intro e
            have he := congrArg Fin.val e
            simp [j] at he <;> omega
          have old {i : Fin (n+1)} (hi : i.val ≤ m+1) (he : i ≠ j) : i.val ≤ m :=
            Nat.le_of_lt_succ (lt_of_le_of_ne hi (fun h => he (Fin.ext h)))
          have far (i : Fin (n+1)) : 1/4 < dist (p i) (center a b) :=
            lt_of_not_ge (fun h => hred i ⟨a, b, h⟩)
          have fresh (i : Fin (n+1)) : p i ≠ center a b :=
            fun e => hred i ⟨a, b, by norm_num [e]⟩
          refine ⟨g, ?_, ?_, ?_⟩
          · intro i k e
            by_cases hi : i = j <;> by_cases hk : k = j
            · exact hi.trans hk.symm
            · exact (fresh k (by simpa [g, hi, hk] using e.symm)).elim
            · exact (fresh i (by simpa [g, hi, hk] using e)).elim
            · exact hp (by simpa [g, hi, hk] using e)
          · intro i hi
            by_cases he : i = j
            · simpa [g, he, h0] using hab
            · simpa [g, he, h0, d] using hr i (old hi he)
          · intro i k hi hk hik
            by_cases ei : i = j
            · have ek : k ≠ j := fun e => hik (ei.trans e.symm)
              simpa [g, ei, ek, dist_comm (center a b) (p k)] using far k
            · by_cases ek : k = j
              · simpa [g, ei, ek] using far i
              · simpa [g, ei, ek, d] using hd i k (old hi ei) (old hk ek) hik
      obtain ⟨f, _, hr, hd⟩ := build n le_rfl
      exact packing f (f 0) (fun i => hr i (Nat.le_of_lt_succ i.isLt))
        (fun i j h => hd i j (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h)
  unfold k
  exact ⟨le_csSup ⟨10 ^ 12, by intro n hn; exact upper n hn⟩ lower,
    csSup_le ⟨3, lower⟩ (by intro n hn; exact upper n hn)⟩

end Erdos214
