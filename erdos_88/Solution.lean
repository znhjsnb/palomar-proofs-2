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
# Erdős Problem 88

*References:*
- [erdosproblems.com/88](https://www.erdosproblems.com/88)
- [Er92b] Erdős, Paul, *Some of my favourite problems in various branches of combinatorics*.
  Matematiche (Catania) (1992), 231-240.
- [Er95] Erdős, Paul, *Some of my favourite problems in number theory, combinatorics, and
  geometry*. Resenhas (1995), 165-186.
- [Er97d] Erdős, Paul, *Some recent problems and results in graph theory*. Discrete Math. (1997),
  81-85.
- [KSSS22] Kwan, M. and Sah, A. and Sauermann, L. and Sawhney, M., *Anticoncentration in Ramsey
  graphs and a proof of the Erdős-McKay conjecture*. Forum Math. Pi 11 (2023), e21.
  [arXiv:2208.02874](https://arxiv.org/abs/2208.02874)
-/

@[expose] public section

open Filter

namespace Erdos88

/--
Erdős and McKay proved the statement of `erdos_88` with $\delta n^2$ replaced by
$\delta (\log n)^2$. Since $(\log n)^2 \leq n^2$, this weaker bound also follows from
`erdos_88`.
-/
theorem erdos_88.variants.erdos_mckay :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < ε * Real.log n → (G.indepNum : ℝ) < ε * Real.log n →
        ∀ m : ℕ, (m : ℝ) ≤ δ * Real.log n ^ 2 →
          ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).edgeSet.ncard = m := by
  classical
  intro ε hε
  let r := 4 * ε
  let t := r⁻¹
  let A := Real.exp t
  let B := Real.exp r
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < t := inv_pos.mpr hr
  have ha : t + 1 ≤ A := Real.add_one_le_exp _
  have hb : r + 1 ≤ B := Real.add_one_le_exp _
  have hA : 1 ≤ A := by linarith
  have hB : 1 ≤ B := by linarith
  have hAB : 1 + B ≤ A * B := by
    have htr : t * r = 1 := by simp [t, hr.ne']
    nlinarith only [htr, mul_le_mul_of_nonneg_right ha (zero_le_one.trans hB),
      mul_le_mul_of_nonneg_left (show r ≤ B by linarith only [hb]) ht.le]
  refine ⟨(t / 2) ^ 2 / 16, by positivity, ?_⟩
  intro n G hc hi m hm
  let w (x y : Fin n) : ℕ := if G.Adj x y then 1 else 0
  let D (s : Finset (Fin n)) := s.sum fun x => s.sum (w x)
  have addD (s : Finset (Fin n)) (x : Fin n) (v : ℕ) (hx : x ∉ s)
      (hv : ∀ y ∈ s, w x y = v) : D (insert x s) = D s + 2 * (v * s.card) := by
    have ws (y : Fin n) : w y x = w x y := by unfold w; rw [G.adj_comm]
    have h₁ : s.sum (w x) = s.sum (fun _ => v) := Finset.sum_congr rfl hv
    have h₂ : (s.sum fun y => w y x) = s.sum (fun _ => v) :=
      Finset.sum_congr rfl fun y hy => (ws y).trans (hv y hy)
    have hxx : w x x = 0 := by simp [w]
    simp only [D, Finset.sum_insert hx, hxx, zero_add, Finset.sum_add_distrib,
      h₁, h₂, Finset.sum_const, nsmul_eq_mul]
    ring_nf <;> simp only [Nat.cast_id] <;> ac_rfl
  have edges (s : Finset (Fin n)) : D s = 2 * (G.induce (s : Set _)).edgeSet.ncard := by
    let H := G.induce (s : Set (Fin n))
    have hd (x : (s : Set (Fin n))) : H.degree x = s.sum (w x.val) := by
      calc
        H.degree x = (H.neighborFinset x).card := by simp
        _ = (s.filter (G.Adj x.val)).card := by
          refine Finset.card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
          · intro y hy
            have hxy : H.Adj x y := by
              simpa only [SimpleGraph.mem_neighborFinset] using hy
            change G.Adj x.val y.val at hxy
            exact Finset.mem_filter.mpr ⟨y.property, hxy⟩
          · intro y hy
            obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
            refine ⟨⟨y, hy⟩, ?_, rfl⟩
            rw [SimpleGraph.mem_neighborFinset]
            change G.Adj x.val y
            exact he
        _ = _ := by simp [w, Finset.sum_boole]
    have he : (H.edgeFinset : Set _) = H.edgeSet := by ext e; simp [SimpleGraph.edgeFinset]
    calc
      D s = Finset.univ.sum (fun x : (s : Set (Fin n)) => H.degree x) := by
        symm
        exact Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property)
          (fun _ _ _ _ e => Subtype.ext e) (fun y hy => ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ => hd x)
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
      _ = 2 * H.edgeSet.ncard := by rw [← he, Set.ncard_coe_finset]
  have grow (H : SimpleGraph (Fin n)) {x : Fin n} {s : Finset (Fin n)}
      (hs : H.IsClique (s : Set _)) (hx : ∀ y ∈ s, H.Adj x y) :
      H.IsClique (↑(insert x s) : Set _) := by
    intro a ha' b hb' hab
    change a ∈ insert x s at ha'
    change b ∈ insert x s at hb'
    rcases Finset.mem_insert.mp ha' with hax | haS <;>
      rcases Finset.mem_insert.mp hb' with hbx | hbS
    · exact (hab (hax.trans hbx.symm)).elim
    · rw [hax]
      exact hx b hbS
    · rw [hbx]
      exact (hx a haS).symm
    · exact hs haS hbS hab
  let cap (u : Finset (Fin n)) (d : ℕ) : Prop :=
    ∀ c i : Finset (Fin n), c ⊆ u → i ⊆ u → G.IsClique (c : Set _) →
      (Gᶜ).IsClique (i : Set _) → c.card + i.card ≤ d
  have nonempty (d k : ℕ) (u : Finset (Fin n)) (h : A ^ d * B ^ k < (u.card : ℝ) + 1) :
      u.Nonempty := by
    have hh : (1 : ℝ) ≤ A ^ d * B ^ k := calc
      1 = (1 : ℝ) ^ d * (1 : ℝ) ^ k := by simp
      _ ≤ _ := by gcongr <;> linarith only [hA, hB]
    apply Finset.card_pos.mp
    exact_mod_cast (show (0 : ℝ) < u.card by linarith only [hh, h])
  have build : ∀ d (u : Finset (Fin n)), cap u d → ∀ k m : ℕ,
      2 * m + k ≤ k * k → A ^ d * B ^ k < (u.card : ℝ) + 1 →
      ∃ s : Finset (Fin n), s ⊆ u ∧ s.card = k ∧ D s = 2 * m := by
    intro d
    induction d with
    | zero =>
      intro u hu k m _ hsize
      obtain ⟨x, hx⟩ := nonempty 0 k u hsize
      have h := hu {x} ∅ (by simpa using hx) (Finset.empty_subset _) (by simp) (by simp)
      simp at h
    | succ d ih =>
      intro u hu k m htri hsize
      cases k with
      | zero =>
        have hm₀ : m = 0 := by omega
        exact ⟨∅, Finset.empty_subset _, rfl, by simp [D, hm₀]⟩
      | succ k =>
        obtain ⟨x, hx⟩ := nonempty (d + 1) (k + 1) u hsize
        let side (v : ℕ) := (u.erase x).filter fun y => w x y = v
        have sub (v : ℕ) : side v ⊆ u :=
          (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        have miss (v : ℕ) : x ∉ side v := by simp [side]
        have val {v y} (h : y ∈ side v) : w x y = v := (Finset.mem_filter.mp h).2
        have child (v : ℕ) : cap (side v) d := by
          intro c i sc si ec ei
          by_cases hv : v = 1
          · have hxy (y) (hy : y ∈ c) : G.Adj x y := by
              by_contra hn
              have h := val (sc hy)
              simp [w, hn, hv] at h
            have h := hu (insert x c) i (Finset.insert_subset_iff.mpr ⟨hx, sc.trans (sub v)⟩)
              (si.trans (sub v)) (grow G ec hxy) ei
            rw [Finset.card_insert_of_notMem (fun h => miss v (sc h))] at h
            omega
          · have hxy (y) (hy : y ∈ i) : (Gᶜ).Adj x y := by
              have hne : x ≠ y := by rintro rfl; exact miss v (si hy)
              have hn : ¬ G.Adj x y := fun h => hv (by simpa [w, h] using (val (si hy)).symm)
              constructor <;> assumption
            have h := hu c (insert x i) (sc.trans (sub v))
              (Finset.insert_subset_iff.mpr ⟨hx, si.trans (sub v)⟩) ec (grow (Gᶜ) ei hxy)
            rw [Finset.card_insert_of_notMem (fun h => miss v (si h))] at h
            omega
        let b : ℕ := if k ≤ m then 1 else 0
        let c : ℕ := if k ≤ m then 0 else 1
        have hbc : b ≠ c := by by_cases h : k ≤ m <;> simp [b, c, h]
        have dis : Disjoint (side b) (side c) := by
          apply Finset.disjoint_left.mpr
          intro y hy hy'
          exact hbc ((val hy).symm.trans (val hy'))
        have parts : side b ∪ side c = u.erase x := by
          ext y
          by_cases e : G.Adj x y <;> by_cases h : k ≤ m <;> simp [side, b, c, w, e, h]
        have cards : ((side b).card : ℝ) + (side c).card + 1 = u.card := by
          exact_mod_cast (show (side b).card + (side c).card + 1 = u.card by
            rw [← Finset.card_union_of_disjoint dis, parts, Finset.card_erase_of_mem hx]
            have := Finset.card_pos.mpr (show u.Nonempty from ⟨x, hx⟩)
            omega)
        by_cases fit : A ^ d * B ^ k < ((side b).card : ℝ) + 1
        · have small : b * k ≤ m ∧ 2 * (m - b * k) + k ≤ k * k := by
            by_cases h : k ≤ m
            · simp only [b, if_pos h, one_mul]
              exact ⟨h, by nlinarith only [htri, Nat.sub_add_cancel h]⟩
            · simp only [b, if_neg h, zero_mul, Nat.zero_le, Nat.sub_zero, true_and]
              cases k with
              | zero => omega
              | succ j =>
                have hj : m ≤ j := by omega
                cases j with
                | zero => omega
                | succ j => nlinarith only [hj, Nat.zero_le (j * j), Nat.zero_le j]
          obtain ⟨s, hs, hk, he⟩ := ih (side b) (child b) k (m - b * k) small.2 fit
          have hxs : x ∉ s := fun h => miss b (hs h)
          refine ⟨insert x s, Finset.insert_subset_iff.mpr ⟨hx, hs.trans (sub b)⟩,
            by rw [Finset.card_insert_of_notMem hxs, hk], ?_⟩
          rw [addD s x b hxs (fun y hy => val (hs hy)), hk, he, ← Nat.mul_add,
            Nat.sub_add_cancel small.1]
        · have bound : A ^ d * B ^ k + A ^ d * B ^ (k + 1) ≤ A ^ (d + 1) * B ^ (k + 1) := by
            have hp := mul_nonneg (pow_nonneg (zero_le_one.trans hA) d)
              (pow_nonneg (zero_le_one.trans hB) k)
            simp only [pow_succ]
            nlinarith only [mul_le_mul_of_nonneg_left hAB hp]
          have fit' : A ^ d * B ^ (k + 1) < ((side c).card : ℝ) + 1 := by
            linarith only [le_of_not_gt fit, cards, hsize, bound]
          obtain ⟨s, hs, hk, he⟩ := ih (side c) (child c) (k + 1) m htri fit'
          exact ⟨s, hs.trans (sub c), hk, he⟩
  have hcap : cap Finset.univ (G.cliqueNum + G.indepNum) := by
    intro c i _ _ ec ei
    apply Nat.add_le_add
    all_goals
      simp only [SimpleGraph.indepNum, SimpleGraph.cliqueNum]
      apply le_csSup
      · refine ⟨n, ?_⟩
        rintro j ⟨s, hs, hj⟩
        have h : s.card ≤ n := by simpa using Finset.card_le_univ s
        omega
    · exact ⟨c, ec, rfl⟩
    · refine ⟨i, ?_, rfl⟩
      intro a ha' b hb' hab
      simpa [SimpleGraph.compl_adj, hab] using (ei ha' hb' hab)
  have hL : 0 < Real.log n := by
    by_contra! h
    linarith only [hc, mul_nonpos_of_nonneg_of_nonpos hε.le h,
      (Nat.cast_nonneg G.cliqueNum : (0 : ℝ) ≤ G.cliqueNum)]
  let z := t / 2 * Real.log n
  let k := Nat.floor z
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hk : (k : ℝ) ≤ z := Nat.floor_le hz
  have hk' : z < (k : ℝ) + 1 := Nat.lt_floor_add_one z
  have h16 : 16 * m ≤ (k + 1) ^ 2 := by
    have h : (16 : ℝ) * m ≤ z ^ 2 := by dsimp only [z]; nlinarith only [hm]
    have h' : z ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by gcongr <;> linarith
    exact_mod_cast h.trans h'
  have htri : 2 * m + k ≤ k * k := by
    by_cases e : 2 ≤ k
    · nlinarith only [h16, Nat.mul_le_mul_right k e, e]
    · have he : k = 0 ∨ k = 1 := by omega
      rcases he with he | he <;> simp [he] at h16 ⊢ <;> omega
  have hn : n ≠ 0 := by intro e; simp [e] at hL
  have hroot : A ^ (G.cliqueNum + G.indepNum) * B ^ k ≤ (n : ℝ) := by
    have hsum : (↑(G.cliqueNum + G.indepNum) : ℝ) ≤ ε * Real.log n + ε * Real.log n := by
      rw [Nat.cast_add]
      exact add_le_add hc.le hi.le
    calc
      _ = Real.exp ((↑(G.cliqueNum + G.indepNum) : ℝ) * t + (k : ℝ) * r) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log n) := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (ε * Real.log n + ε * Real.log n) * t + z * r :=
            add_le_add (mul_le_mul_of_nonneg_right hsum ht.le) (mul_le_mul_of_nonneg_right hk hr.le)
          _ = _ := by dsimp [z, t, r]; field_simp [hε.ne'] <;> ring
      _ = _ := Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hn)
  obtain ⟨s, _, _, hs⟩ := build _ Finset.univ hcap k m htri (by
    simp only [Finset.card_univ, Fintype.card_fin]
    linarith only [hroot])
  exact ⟨s, by have he := edges s; omega⟩

end Erdos88
