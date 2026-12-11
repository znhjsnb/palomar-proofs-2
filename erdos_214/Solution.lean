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
# Erdős Problem 214 (Juhász 12-Point Counterexample) (Solution)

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

theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := by
  intro H
  let X (p : ℝ²) := 80 * p 0
  let Y (p : ℝ²) := 80 * p 1
  let pt (a b : ℝ) : ℝ² := !₂[a / 80, b / 80]
  have px (a b : ℝ) : X (pt a b) = a := by
    change 80 * (a / 80) = a
    ring
  have py (a b : ℝ) : Y (pt a b) = b := by
    change 80 * (b / 80) = b
    ring
  let D (p q : ℝ²) := (X p - X q)^2 + (Y p - Y q)^2
  have ds (p q : ℝ²) : D p q = 6400 * (dist p q)^2 := by
    first
    | rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp [D, X, Y, Real.dist_eq, Real.norm_eq_abs, sq_abs] <;> ring
    | rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp [D, X, Y, Real.norm_eq_abs, sq_abs] <;> ring
  let C (m n : ℤ) := pt (160 * (m : ℝ) + 80 * (n : ℝ)) (140 * (n : ℝ))
  let S : Set ℝ² := {p | ∃ m n : ℤ, dist p (C m n) < 1 / 2}
  have sep (m n a b : ℤ) (h : dist (C m n) (C a b) < 2) : C m n = C a b := by
    let u := m - a
    let v := n - b
    let d := dist (C m n) (C a b)
    change d < 2 at h
    have hd : 0 ≤ d := dist_nonneg
    have e : 6400 * d^2 =
        25600 * ((u : ℝ)^2 + (u : ℝ) * v + (v : ℝ)^2) + 400 * (v : ℝ)^2 := by
      dsimp only [d]
      rw [← ds]
      simp only [D, C, px, py, u, v, Int.cast_sub] <;> ring
    have hq : (u : ℝ)^2 + (u : ℝ) * v + (v : ℝ)^2 < 1 := by
      nlinarith only [e, sq_nonneg (v : ℝ),
        mul_pos (sub_pos.mpr h) (show 0 < 2 + d by linarith only [hd])]
    have hi : u^2 + u*v + v^2 < 1 := by exact_mod_cast hq
    have hz : (u : ℝ)^2 + (u : ℝ) * v + (v : ℝ)^2 ≤ 0 := by
      exact_mod_cast (show u^2 + u*v + v^2 ≤ 0 by omega)
    have h0 : d^2 = 0 := by
      nlinarith only [e, hz, sq_nonneg (2 * (u : ℝ) + v), sq_nonneg (v : ℝ), sq_nonneg d]
    exact dist_eq_zero.mp (show d = 0 by simpa using h0)
  have avoid : UnitDistanceAvoiding S := by
    rintro x ⟨m, n, hx⟩ y ⟨a, b, hy⟩ e
    have h₁ := dist_triangle (C m n) x y
    have h₂ := dist_triangle (C m n) y (C a b)
    rw [dist_comm (C m n) x] at h₁
    have he := sep m n a b (by linarith only [h₁, h₂, hx, hy, e])
    rw [he] at hx
    have h₃ := dist_triangle x (C a b) y
    rw [dist_comm (C a b) y] at h₃
    linarith only [hx, hy, e, h₃]
  have region (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 80) (hy : 0 ≤ y)
      (h : 4*x + 7*y ≤ 650) : x^2 + y^2 ≤ 94^2 := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx'),
      mul_nonneg (show 0 ≤ 650 - 4*x - 7*y by linarith only [h])
        (show 0 ≤ 650 - 4*x + 7*y by linarith only [hx', hy])]
  have tile (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 80) (hy : 0 ≤ y) (hy' : y ≤ 140) :
      x^2 + y^2 ≤ 94^2 ∨ (x-80)^2 + (y-140)^2 ≤ 94^2 := by
    rcases le_total (4*x + 7*y) 650 with h | h
    · exact Or.inl (region x y hx hx' hy h)
    · right
      have e := region (80-x) (140-y) (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith only [e]
  have cell (w s : ℝ) (hs : 0 < s) : ∃ k : ℤ, 0 ≤ w - s*k ∧ w - s*k ≤ s := by
    refine ⟨⌊w/s⌋, ?_⟩
    have l := (le_div_iff₀ hs).mp (Int.floor_le (w/s))
    have r := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (w/s))
    push_cast at r
    constructor <;> nlinarith only [l, r]
  have near (q : ℝ²) : ∃ m n : ℤ, D q (C m n) ≤ 94^2 := by
    obtain ⟨n, hy, hy'⟩ := cell (Y q) 140 (by norm_num)
    obtain ⟨m, hx, hx'⟩ := cell (X q - 80 * (n : ℝ)) 160 (by norm_num)
    let x := X q - 80 * (n : ℝ) - 160 * (m : ℝ)
    let y := Y q - 140 * (n : ℝ)
    change 0 ≤ x at hx
    change x ≤ 160 at hx'
    have l : D q (C m n) = x^2 + y^2 := by
      simp only [D, C, px, py, x, y] <;> ring
    have r : D q (C (m+1) n) = (160-x)^2 + y^2 := by
      simp only [D, C, px, py, x, y, Int.cast_add, Int.cast_one] <;> ring
    have t : D q (C m (n+1)) = (x-80)^2 + (y-140)^2 := by
      simp only [D, C, px, py, x, y, Int.cast_add, Int.cast_one] <;> ring
    rcases le_total x 80 with h | h
    · rcases tile x y hx h hy hy' with e | e
      · exact ⟨m, n, l.le.trans e⟩
      · exact ⟨m, n+1, t.le.trans e⟩
    · rcases tile (160-x) y (by linarith only [hx']) (by linarith only [h]) hy hy' with e | e
      · exact ⟨m+1, n, r.le.trans e⟩
      · exact ⟨m, n+1, t.le.trans (by nlinarith only [e])⟩
  let T : Fin 12 → ℤ × ℤ :=
    ![(-72,-31), (-24,-31), (24,-31), (72,-31), (-72,31), (-24,31),
      (24,31), (72,31), (-36,-78), (36,-78), (-36,78), (36,78)]
  let A (i : Fin 12) : ℝ := (T i).1
  let B (i : Fin 12) : ℝ := (T i).2
  let K (i : Fin 12) := pt (A i) (B i)
  have inj : Function.Injective K := by
    have et : Function.Injective T := by
      change ∀ i j : Fin 12, T i = T j → i = j
      dsimp only [T]
      decide
    intro i j h
    apply et
    apply Prod.ext
    · have w : A i = A j := by simpa only [K, px] using congrArg X h
      dsimp only [A] at w
      exact_mod_cast w
    · have w : B i = B j := by simpa only [K, py] using congrArg Y h
      dsimp only [B] at w
      exact_mod_cast w
  have hit (x y : ℝ) (h : x^2 + y^2 ≤ 94^2) :
      ∃ i, (x - A i)^2 + (y - B i)^2 < 1600 := by
    obtain ⟨xl, xu⟩ : -94 ≤ x ∧ x ≤ 94 := by
      constructor <;> nlinarith only [h, sq_nonneg y, sq_nonneg (x-94), sq_nonneg (x+94)]
    obtain ⟨yl, yu⟩ : -94 ≤ y ∧ y ≤ 94 := by
      constructor <;> nlinarith only [h, sq_nonneg x, sq_nonneg (y-94), sq_nonneg (y+94)]
    have rect (a b : ℤ) (r s : ℝ) (hab : ∃ i, T i = (a,b)) (hrs : r^2 + s^2 < 1600)
        (hx : (a : ℝ)-r ≤ x ∧ x ≤ (a : ℝ)+r) (hy : (b : ℝ)-s ≤ y ∧ y ≤ (b : ℝ)+s) :
        ∃ i, (x - A i)^2 + (y - B i)^2 < 1600 := by
      obtain ⟨i, hi⟩ := hab
      refine ⟨i, ?_⟩
      simp only [A, B, hi]
      nlinarith only [hrs, mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
        mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]
    by_cases hm : -62 ≤ y ∧ y ≤ 62
    · obtain ⟨hl, hu⟩ := hm
      have col (a : ℤ) (i j : Fin 12) (lo : T i = (a, -31)) (hi : T j = (a, 31))
          (hx : (a : ℝ) - 24 ≤ x ∧ x ≤ (a : ℝ) + 24) :
          ∃ k, (x - A k)^2 + (y - B k)^2 < 1600 := by
        rcases le_total y 0 with e | e
        · refine rect a (-31) 24 31 ⟨i, lo⟩ (by norm_num) hx ?_
          constructor <;> norm_num <;> linarith only [hl, e]
        · refine rect a 31 24 31 ⟨j, hi⟩ (by norm_num) hx ?_
          constructor <;> norm_num <;> linarith only [hu, e]
      rcases le_total x (-48) with h₁ | h₁
      · refine col (-72) 0 4 rfl rfl ?_
        constructor <;> norm_num <;> linarith only [xl, h₁]
      · rcases le_total x 0 with h₂ | h₂
        · refine col (-24) 1 5 rfl rfl ?_
          constructor <;> norm_num <;> linarith only [h₁, h₂]
        · rcases le_total x 48 with h₃ | h₃
          · refine col 24 2 6 rfl rfl ?_
            constructor <;> norm_num <;> linarith only [h₂, h₃]
          · refine col 72 3 7 rfl rfl ?_
            constructor <;> norm_num <;> linarith only [h₃, xu]
    · have big : y ≤ -62 ∨ 62 ≤ y := by
        rcases le_total y (-62) with e | e
        · exact Or.inl e
        · exact Or.inr (le_of_not_ge (fun w => hm ⟨e, w⟩))
      have yy : 3844 ≤ y^2 := by
        rcases big with e | e <;> nlinarith only [e, sq_nonneg (y-62), sq_nonneg (y+62)]
      obtain ⟨hl, hu⟩ : -72 ≤ x ∧ x ≤ 72 := by
        constructor <;> nlinarith only [h, yy, sq_nonneg (x-72), sq_nonneg (x+72)]
      have col (a : ℤ) (i j : Fin 12) (lo : T i = (a, -78)) (hi : T j = (a, 78))
          (hx : (a : ℝ) - 36 ≤ x ∧ x ≤ (a : ℝ) + 36) :
          ∃ k, (x - A k)^2 + (y - B k)^2 < 1600 := by
        rcases big with e | e
        · refine rect a (-78) 36 16 ⟨i, lo⟩ (by norm_num) hx ?_
          constructor <;> norm_num <;> linarith only [yl, e]
        · refine rect a 78 36 16 ⟨j, hi⟩ (by norm_num) hx ?_
          constructor <;> norm_num <;> linarith only [yu, e]
      rcases le_total x 0 with e | e
      · refine col (-36) 8 10 rfl rfl ?_
        constructor <;> norm_num <;> linarith only [hl, e]
      · refine col 36 9 11 rfl rfl ?_
        constructor <;> norm_num <;> linarith only [hu, e]
  obtain ⟨p, red, hp⟩ := H S avoid K inj
  have eqd (i j : Fin 12) : D (p i) (p j) = (A i - A j)^2 + (B i - B j)^2 := by
    have e : dist (p i) (p j) = dist (K i) (K j) := by
      first
      | exact hp.dist_eq i j
      | exact (hp.dist_eq i j).symm
      | exact (congruent_iff_dist_eq.mp hp) i j
      | exact ((congruent_iff_dist_eq.mp hp) i j).symm
      | exact hp i j
      | exact (hp i j).symm
      | simpa using congrArg ENNReal.toReal (hp i j)
      | simpa using (congrArg ENNReal.toReal (hp i j)).symm
    rw [ds, e, ← ds]
    simp only [D, K, px, py]
  have a0 : A 0 = -72 := by change ((-72 : ℤ) : ℝ) = -72; norm_num
  have a1 : A 1 = -24 := by change ((-24 : ℤ) : ℝ) = -24; norm_num
  have a4 : A 4 = -72 := by change ((-72 : ℤ) : ℝ) = -72; norm_num
  have b0 : B 0 = -31 := by change ((-31 : ℤ) : ℝ) = -31; norm_num
  have b1 : B 1 = -31 := by change ((-31 : ℤ) : ℝ) = -31; norm_num
  have b4 : B 4 = 31 := by change ((31 : ℤ) : ℝ) = 31; norm_num
  have h10 : D (p 1) (p 0) = 2304 := (eqd 1 0).trans (by norm_num [a1, a0, b1, b0])
  change (X (p 1) - X (p 0))^2 + (Y (p 1) - Y (p 0))^2 = 2304 at h10
  let u := (X (p 1) - X (p 0)) / 48
  let v := (Y (p 1) - Y (p 0)) / 48
  have hn : u^2 + v^2 = 1 := by
    dsimp only [u, v]
    linear_combination (1/2304 : ℝ) * h10
  let f (q : ℝ²) := (X q - X (p 0))*u + (Y q - Y (p 0))*v
  let g (q : ℝ²) := (Y q - Y (p 0))*u - (X q - X (p 0))*v
  have rot (z w : ℝ²) : (f z - f w)^2 + (g z - g w)^2 = D z w := by
    dsimp only [f, g, D]
    linear_combination ((X z - X w)^2 + (Y z - Y w)^2) * hn
  have rr (i j : Fin 12) : (f (p i) - f (p j))^2 + (g (p i) - g (p j))^2 =
      (A i - A j)^2 + (B i - B j)^2 := (rot _ _).trans (eqd i j)
  have f0 : f (p 0) = 0 := by simp [f]
  have g0 : g (p 0) = 0 := by simp [g]
  have f1 : f (p 1) = 48 := by
    dsimp only [f, u, v]
    linear_combination (1/48 : ℝ) * h10
  have g1 : g (p 1) = 0 := by dsimp only [g, u, v]; ring
  have fk (i : Fin 12) : f (p i) = A i + 72 := by
    have e := rr i 0
    have e' := rr i 1
    simp only [f0, g0, a0, b0] at e
    simp only [f1, g1, a1, b1] at e'
    linear_combination (1/96 : ℝ) * e - (1/96 : ℝ) * e'
  have f4 : f (p 4) = 0 := by norm_num [fk, a4]
  have gg : (g (p 4))^2 = 3844 := by
    have e := rr 4 0
    simp only [f4, f0, g0, a4, a0, b4, b0] at e
    linear_combination e
  let t := g (p 4) / 62
  have ht : t^2 = 1 := by
    dsimp only [t]
    linear_combination (1/3844 : ℝ) * gg
  have gk (i : Fin 12) : t * g (p i) = B i + 31 := by
    have e := rr i 0
    have e' := rr i 4
    simp only [f0, g0, a0, b0] at e
    simp only [f4, a4, b4] at e'
    dsimp only [t]
    linear_combination (1/124 : ℝ) * e - (1/124 : ℝ) * e' + (1/124 : ℝ) * gg
  have iso (z w : ℝ²) : (f z - f w)^2 + (t*g z - t*g w)^2 = D z w := by
    linear_combination (g z - g w)^2 * ht + rot z w
  let o := pt (X (p 0) + 72*u - 31*t*v) (Y (p 0) + 72*v + 31*t*u)
  have fo : f o = 72 := by
    simp only [f, o, px, py]
    linear_combination 72 * hn
  have go' : g o = 31*t := by
    simp only [g, o, px, py]
    linear_combination (31*t) * hn
  have go : t*g o = 31 := by
    rw [go']
    linear_combination 31 * ht
  obtain ⟨m, n, hc⟩ := near o
  let z := C m n
  change D o z ≤ 94^2 at hc
  rw [← iso, fo, go] at hc
  obtain ⟨i, hi⟩ := hit (f z - 72) (t*g z - 31) (by nlinarith only [hc])
  have hd : D (p i) z < 1600 := by
    rw [← iso, fk, gk]
    nlinarith only [hi]
  rw [ds] at hd
  apply red i
  refine ⟨m, n, ?_⟩
  change dist (p i) z < 1 / 2
  nlinarith only [hd, sq_nonneg (dist (p i) z - 1/2)]

end Erdos214
