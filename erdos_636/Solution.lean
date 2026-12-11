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
# Erdős Problem 636

*References:*
- [erdosproblems.com/636](https://www.erdosproblems.com/636)
- [AlKo09] Alon, N. and Kostochka, A. V., *Induced subgraphs with distinct sizes*.
  Random Structures Algorithms 34 (2009), 45-53.
- [Er93] Erdős, Paul, *Some of my favorite solved and unsolved problems in graph theory*.
  Quaestiones Math. (1993), 333-350.
- [Er97d] Erdős, Paul, *Some recent problems and results in graph theory*. Discrete Math. (1997),
  81-85.
- [KwSu21] Kwan, M. and Sudakov, B., *Proof of a conjecture on induced subgraphs of Ramsey graphs*.
  Trans. Amer. Math. Soc. 372 (2019), 5571-5594.
  [arXiv:1712.05656](https://arxiv.org/abs/1712.05656)
-/

@[expose] public section

open Filter

namespace Erdos636

/--
`G` contains at least `k` many induced subgraphs which pairwise differ in either the number of
vertices or the number of edges, that is, there is a family of at least `k` many sets of vertices
such that any two of them have different sizes or induce different numbers of edges.
-/

def HasManyDistinctInducedSubgraphs {V : Type*} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∃ 𝒮 : Set (Set V), 𝒮.Pairwise (fun s t => s.ncard ≠ t.ncard ∨
      (G.induce s).edgeSet.ncard ≠ (G.induce t).edgeSet.ncard) ∧
    k ≤ (𝒮.ncard : ℝ)

/--
Erdős, Faudree, and Sós note that the exponent $5/2$ would be best possible: there are graphs on
$n$ vertices with no complete graph or independent set on $\gg \log n$ many vertices which contain
only $O(n^{5/2})$ induced subgraphs that pairwise differ in either the number of vertices or the
number of edges. For example, the random graph $G(n, 1/2)$ has this property with high
probability. This is the remark following Theorem 1.1 in [KwSu21], where it is proved in sketch
form by a concentration inequality and a union bound; see also [AlKo09, Section 4].
-/
theorem erdos_636.variants.best_possible :
    ∃ C > (0 : ℝ), ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < C * Real.log n ∧ (G.indepNum : ℝ) < C * Real.log n ∧
        ¬ HasManyDistinctInducedSubgraphs G (K * (n : ℝ) ^ (5 / 2 : ℝ)) := by
  classical
  have wager (x : ℝ) (hx : -(1 / 2 : ℝ) ≤ x) :
      Real.exp (x - 2 * x ^ 2) ≤ 1 + x := by
    calc
      _ = 1 / Real.exp (-(x - 2 * x ^ 2)) := by rw [Real.exp_neg, one_div, inv_inv]
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).2 <| calc
        1 ≤ (1 + x) * (-(x - 2 * x ^ 2) + 1) := by
          nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2 * x by linarith)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  have color {I J : Type} [Fintype I] [Fintype J] (p : J → Finset I)
      (d : J → Bool) (a c : J → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 / 2)
      (hc : (∑ j, Real.exp (-c j)) ≤ 1) :
      ∃ b : I → Bool, ∀ j,
        (2 * (((p j).filter fun i => b i = d j).card : ℝ) - (p j).card) * a j -
          2 * (p j).card * (a j) ^ 2 ≤ c j := by
    let g (i : I) (v : Bool) (j : J) : ℝ := if i ∈ p j then
      (if v = d j then a j else -a j) - 2 * (a j) ^ 2 else 0
    have step (i j) : Real.exp (g i true j) + Real.exp (g i false j) ≤ 2 := by
      have hp := wager (a j) (by linarith [(ha j).1])
      have hm := wager (-a j) (by linarith [(ha j).2])
      rw [show (-a j) ^ 2 = (a j) ^ 2 by ring] at hm
      by_cases hi : i ∈ p j
      · cases hd : d j <;> simp [g, hi, hd] <;> linarith only [hp, hm]
      · norm_num [g, hi]
    let w (t : Finset I) (b : I → Bool) (j : J) :=
      Real.exp ((∑ i ∈ t, g i (b i) j) - c j)
    have aux (t : Finset I) : ∃ b : I → Bool, (∑ j, w t b j) ≤ 1 := by
      induction t using Finset.induction_on with
      | empty => exact ⟨fun _ => false, by simpa [w] using hc⟩
      | @insert i t hi ih =>
        obtain ⟨b, hb⟩ := ih
        let u (z : Bool) (k : I) := if k = i then z else b k
        have hw (z j) : w (insert i t) (u z) j = w t b j * Real.exp (g i z j) := by
          have he : (∑ k ∈ t, g k (u z k) j) = ∑ k ∈ t, g k (b k) j := by
            apply Finset.sum_congr rfl
            intro k hk
            simp [u, show k ≠ i from fun e => hi (e ▸ hk)]
          dsimp only [w]
          rw [Finset.sum_insert hi, he, ← Real.exp_add]
          simp only [u, if_pos rfl]
          congr 1 <;> ring
        have hboth : (∑ j, w (insert i t) (u true) j) +
            (∑ j, w (insert i t) (u false) j) ≤ 2 := calc
          _ = ∑ j, w t b j * (Real.exp (g i true j) + Real.exp (g i false j)) := by
            simp only [hw, mul_add, Finset.sum_add_distrib]
          _ ≤ ∑ j, w t b j * 2 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (step i j) (Real.exp_pos _).le
          _ ≤ 2 := by rw [← Finset.sum_mul]; linarith only [hb]
        by_cases h : (∑ j, w (insert i t) (u true) j) ≤ 1
        · exact ⟨u true, h⟩
        · exact ⟨u false, by linarith only [h, hboth]⟩
    obtain ⟨b, hb⟩ := aux Finset.univ
    refine ⟨b, fun j => ?_⟩
    have hj : w Finset.univ b j ≤ 1 :=
      (Finset.single_le_sum (f := w Finset.univ b) (fun k _ => (Real.exp_pos _).le)
        (Finset.mem_univ j)).trans hb
    have hh := Real.exp_le_one_iff.mp hj
    change (∑ i : I, g i (b i) j) - c j ≤ 0 at hh
    have hf : (Finset.univ.filter fun i : I => i ∈ p j) = p j := by ext; simp
    have hs (i : I) : (if b i = d j then a j else -a j) =
        (if b i = d j then 2 * a j else 0) - a j := by split_ifs <;> ring
    simp only [g, hs, ← Finset.sum_filter, hf, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul] at hh
    linarith only [hh]
  refine ⟨256, by norm_num, 128, Filter.eventually_atTop.2 ⟨4, ?_⟩⟩
  intro n hn
  let V := Fin n
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : (1 / 2 : ℝ) ≤ Real.log n := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hn0)
    rw [Real.log_inv] at h
    have hi : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  let q : ℕ := ⌈Real.sqrt n⌉₊
  have hs1 : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by linarith)
  have hq : Real.sqrt n ≤ (q : ℝ) := Nat.le_ceil _
  have hq0 : (0 : ℝ) < q := by linarith
  have hq' : (q : ℝ) ≤ 2 * Real.sqrt n := by
    have h : (q : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  have hnq : (n : ℝ) ≤ (q : ℝ) ^ 2 := calc
    _ = (Real.sqrt n) ^ 2 := (Real.sq_sqrt hn0.le).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
  let a (u : Bool) : ℝ := if u then 1 / 4 else 1 / (2 * (q : ℝ))
  let c (u : Bool) (s : Finset V) : ℝ :=
    (if u then (s.card : ℝ) * Real.log n else (n : ℝ)) + 4
  have ha (u : Bool) : 0 ≤ a u ∧ a u ≤ 1 / 2 := by
    cases u
    · exact ⟨by dsimp [a]; positivity,
        (div_le_div_iff₀ (show (0 : ℝ) < 2 * q by positivity) (by norm_num)).2
          (by linarith only [hs1, hq])⟩
    · norm_num [a]
  have mass (x : ℝ) : (∑ s : Finset V, x ^ s.card) = (x + 1) ^ n := calc
    _ = ∏ _i : V, (x + 1) := by rw [Finset.prod_add] <;> simp
    _ = _ := by simp [V]
  have hu : (∑ s : Finset V, Real.exp (-c false s)) ≤ Real.exp (-4) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h : (2 : ℝ) ^ n ≤ Real.exp n := by
      simpa only [← Real.exp_nat_mul, mul_one] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 n
    calc
      _ = (2 : ℝ) ^ n * Real.exp (-((n : ℝ) + 4)) := by
        simp [c, V, nsmul_eq_mul, Fintype.card_finset]
      _ ≤ Real.exp n * Real.exp (-((n : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  have hv : (∑ s : Finset V, Real.exp (-c true s)) ≤ Real.exp (-3) := by
    have he (s : Finset V) : Real.exp (-c true s) =
        (n : ℝ)⁻¹ ^ s.card * Real.exp (-4) := by
      rw [show -c true s = (s.card : ℝ) * (-Real.log n) + (-4) by dsimp [c]; ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hn0]
    simp_rw [he]
    rw [← Finset.sum_mul, mass]
    calc
      _ ≤ Real.exp ((n : ℝ)⁻¹) ^ n * Real.exp (-4) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hn0.ne', ← Real.exp_add] <;> norm_num
  have hc : (∑ j : Bool × Bool × Finset V, Real.exp (-c j.1 j.2.2)) ≤ 1 := by
    have h3 : Real.exp (-3) ≤ (1 / 4 : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [Real.add_one_le_exp 3]
    have h4 := (Real.exp_le_exp.mpr (by norm_num : (-4 : ℝ) ≤ -3)).trans h3
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    linarith only [hu, hv, h3, h4]
  let P (s : Finset V) := s.powersetCard 2
  obtain ⟨b, hb⟩ := color (J := Bool × Bool × Finset V) (fun j => P j.2.2)
    (fun j => j.2.1) (fun j => a j.1) (fun j => c j.1 j.2.2) (fun j => ha j.1) hc
  let N (s : Finset V) (d : Bool) := ((P s).filter fun e => b e = d).card
  have score (u d : Bool) (s : Finset V) :
      (2 * (N s d : ℝ) - (P s).card) * a u - 2 * (P s).card * (a u) ^ 2 ≤ c u s :=
    hb (u, d, s)
  have count (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.choose_succ_succ]
      simp only [Nat.choose_one_right, Nat.succ_eq_add_one]
      nlinarith only [ih]
  have hc2 (s : Finset V) : 2 * ((P s).card : ℝ) + s.card = (s.card : ℝ) ^ 2 := by
    exact_mod_cast (show 2 * (P s).card + s.card = s.card ^ 2 by simpa [P] using count s.card)
  have hsize (s : Finset V) : s.card ≤ n := by simpa [V] using Finset.card_le_univ s
  let B := 8 * n * q
  have upper (s : Finset V) (d : Bool) : 2 * N s d ≤ (P s).card + B := by
    have hsn : (s.card : ℝ) ≤ n := by exact_mod_cast hsize s
    have hm : ((P s).card : ℝ) ≤ n * (q : ℝ) ^ 2 := by
      nlinarith only [hc2 s, pow_le_pow_left₀ (Nat.cast_nonneg _) hsn 2,
        mul_le_mul_of_nonneg_left hnq hn0.le, Nat.cast_nonneg (α := ℝ) s.card,
        Nat.cast_nonneg (α := ℝ) (P s).card]
    have hp : 2 * ((P s).card : ℝ) * (1 / (2 * (q : ℝ))) ^ 2 ≤ n := by
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
      apply (div_le_iff₀ (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hq0) 2)).2
      nlinarith only [hm, mul_nonneg hn0.le (sq_nonneg (q : ℝ))]
    have hh := score false d s
    change (2 * (N s d : ℝ) - (P s).card) * (1 / (2 * (q : ℝ))) -
      2 * (P s).card * (1 / (2 * (q : ℝ))) ^ 2 ≤ (n : ℝ) + 4 at hh
    have hd : (2 * (N s d : ℝ) - (P s).card) / (2 * (q : ℝ)) ≤ 3 * n := calc
      _ = (2 * (N s d : ℝ) - (P s).card) * (1 / (2 * (q : ℝ))) := by simp [div_eq_mul_inv]
      _ ≤ _ := by linarith only [hh, hp, hn4]
    have h := (div_le_iff₀ (show (0 : ℝ) < 2 * q by positivity)).mp hd
    have hout : 2 * (N s d : ℝ) ≤ (P s).card + 8 * (n : ℝ) * q := by
      nlinarith only [h, mul_nonneg hn0.le hq0.le]
    exact_mod_cast hout
  have lower (s : Finset V) : (P s).card ≤ 2 * N s true + B := by
    have splitCount (t : Finset (Finset V)) :
        (t.filter fun e => b e = true).card + (t.filter fun e => b e = false).card = t.card := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert e t he ih => cases h : b e <;> simp [Finset.filter_insert, he, h] <;> omega
    have ht := splitCount (P s)
    change N s true + N s false = (P s).card at ht
    have h := upper s false
    omega
  have mono (s : Finset V) (d : Bool) (h : ∀ e ∈ P s, b e = d) :
      (s.card : ℝ) < 128 * Real.log n := by
    have he : N s d = (P s).card := by
      apply congrArg Finset.card
      ext e
      exact ⟨fun he => (Finset.mem_filter.mp he).1,
        fun he => Finset.mem_filter.mpr ⟨he, h e he⟩⟩
    have hh := score true d s
    rw [he] at hh
    dsimp [a, c] at hh
    by_contra! hnot
    nlinarith only [hh, hc2 s, hnot, hL, mul_le_mul_of_nonneg_left hnot (Nat.cast_nonneg s.card),
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg s.card)]
  have pair {s e : Finset V} (he : e ∈ P s) :
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ e = {x, y} := by
    obtain ⟨hsub, htwo⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp htwo
    exact ⟨x, hsub (by simp), y, hsub (by simp), hxy, rfl⟩
  let G : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ b {x, y} = true
    symm := by
      try constructor
      rintro x y ⟨hxy, h⟩
      exact ⟨hxy.symm, by rwa [Finset.pair_comm]⟩
    loopless := by
      try constructor
      intro x hx
      exact hx.1 rfl }
  let cap := ⌊128 * Real.log n⌋₊
  have small (k : ℕ) (hk : k ≤ cap) : (k : ℝ) < 256 * Real.log n := by
    have hcap : (cap : ℝ) ≤ 128 * Real.log n := Nat.floor_le (by linarith)
    have hk' : (k : ℝ) ≤ cap := by exact_mod_cast hk
    linarith only [hk', hcap, hL]
  refine ⟨G, small _ ?_, small _ ?_, ?_⟩
  · unfold SimpleGraph.cliqueNum
    apply csSup_le'
    rintro k ⟨s, hs, rfl⟩
    refine Nat.le_floor (mono s true ?_).le
    intro e he
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := pair he
    exact (hs hx hy hxy).2
  · unfold SimpleGraph.indepNum
    apply csSup_le'
    rintro k ⟨s, hs, rfl⟩
    refine Nat.le_floor (mono s false ?_).le
    intro e he
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := pair he
    have h : ¬ G.Adj x y := by
      simpa [SimpleGraph.compl_adj, hxy] using (hs hx hy)
    cases hz : b {x, y} with
    | false => rfl
    | true => exact (h ⟨hxy, hz⟩).elim
  · have cardSet {α : Type} [Fintype α] (s : Set α) : s.ncard = s.toFinset.card := calc
      _ = (↑s.toFinset : Set α).ncard := by simp
      _ = _ := Set.ncard_coe_finset _
    have edges (s : Set V) : (G.induce s).edgeSet.ncard = N s.toFinset true := by
      let F : Sym2 s → Finset V :=
        Sym2.lift ⟨fun x y : s => {(x : V), (y : V)}, fun _ _ => Finset.pair_comm _ _⟩
      have mk (x y : s) : F (Sym2.mk x y) = {(x : V), (y : V)} := rfl
      rw [cardSet]
      change _ = ((P s.toFinset).filter fun e => b e = true).card
      calc
        _ = (G.induce s).edgeFinset.card := by
          apply congrArg Finset.card
          ext e <;> simp only [SimpleGraph.edgeFinset, Set.mem_toFinset]
        _ = _ := by
          have edge_mem (x y : s) : Sym2.mk x y ∈ (G.induce s).edgeFinset ↔
              (x : V) ≠ (y : V) ∧ b {(x : V), (y : V)} = true := by
            simp only [SimpleGraph.edgeFinset, Set.mem_toFinset] <;> rfl
          apply Finset.card_bij (fun e _ => F e)
          · intro e he
            induction e using Sym2.inductionOn with
            | _ x y =>
              obtain ⟨hne, hbit⟩ := (edge_mem x y).mp he
              rw [mk]
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hbit⟩
              · intro z hz
                apply Set.mem_toFinset.mpr
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact x.property
                · obtain rfl := Finset.mem_singleton.mp hz'
                  exact y.property
              · exact Finset.card_eq_two.mpr ⟨(x : V), (y : V), hne, rfl⟩
          · intro e he f hf h
            induction e using Sym2.inductionOn with
            | _ x y =>
              induction f using Sym2.inductionOn with
              | _ z w =>
                change ({(x : V), (y : V)} : Finset V) = {(z : V), (w : V)} at h
                have H (i : V) : (i = (x : V) ∨ i = (y : V)) ↔
                    (i = (z : V) ∨ i = (w : V)) := by
                  simpa using (show i ∈ ({(x : V), (y : V)} : Finset V) ↔
                    i ∈ ({(z : V), (w : V)} : Finset V) by rw [h])
                have hxy := ((edge_mem x y).mp he).1
                rcases (H x).mp (Or.inl rfl) with hx | hx <;>
                  rcases (H y).mp (Or.inr rfl) with hy | hy
                · exact (hxy (hx.trans hy.symm)).elim
                · rw [show x = z from Subtype.ext hx, show y = w from Subtype.ext hy]
                · simp [Sym2.eq_iff, show x = w from Subtype.ext hx, show y = z from Subtype.ext hy]
                · exact (hxy (hx.trans hy.symm)).elim
          · intro e he
            obtain ⟨he, hbit⟩ := Finset.mem_filter.mp he
            obtain ⟨x, hx, y, hy, hxy, rfl⟩ := pair he
            let u : s := ⟨x, Set.mem_toFinset.mp hx⟩
            let v : s := ⟨y, Set.mem_toFinset.mp hy⟩
            exact ⟨Sym2.mk u v, (edge_mem u v).mpr ⟨hxy, hbit⟩, mk u v⟩
    rintro ⟨S, hS, hk⟩
    let f (x : ↥S.toFinset) : Fin (n + 1) × Fin (2 * B + 1) :=
      (⟨x.val.toFinset.card, Nat.lt_succ_of_le (hsize _)⟩,
       ⟨2 * N x.val.toFinset true + B - (P x.val.toFinset).card, by
          have h := upper x.val.toFinset true
          omega⟩)
    have hf : Function.Injective f := by
      intro x y h
      have hsz := congrArg (fun z : Fin (n + 1) × Fin (2 * B + 1) => z.1.val) h
      have hd := congrArg (fun z : Fin (n + 1) × Fin (2 * B + 1) => z.2.val) h
      change x.val.toFinset.card = y.val.toFinset.card at hsz
      change 2 * N x.val.toFinset true + B - (P x.val.toFinset).card =
        2 * N y.val.toFinset true + B - (P y.val.toFinset).card at hd
      have hm : (P x.val.toFinset).card = (P y.val.toFinset).card := by simp [P, hsz]
      have hx := lower x.val.toFinset
      have hy := lower y.val.toFinset
      have he : N x.val.toFinset true = N y.val.toFinset true := by omega
      by_contra hne
      exact (hS (Set.mem_toFinset.mp x.property) (Set.mem_toFinset.mp y.property)
        (fun hxy => hne (Subtype.ext hxy))).elim
        (fun h => h ((cardSet _).trans (hsz.trans (cardSet _).symm)))
        (fun h => h ((edges _).trans (he.trans (edges _).symm)))
    have hcard : S.ncard ≤ (n + 1) * (2 * B + 1) := by
      rw [cardSet]
      simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
        Fintype.card_le_of_injective f hf
    have hw : 2 * (B : ℝ) + 1 ≤ 33 * (n : ℝ) * Real.sqrt n := by
      dsimp only [B]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hq' hn0.le,
        mul_le_mul_of_nonneg_left hs1 hn0.le, hn4]
    apply not_lt_of_ge hk
    calc
      (S.ncard : ℝ) ≤ ((n : ℝ) + 1) * (2 * (B : ℝ) + 1) := by exact_mod_cast hcard
      _ ≤ (2 * (n : ℝ)) * (33 * n * Real.sqrt n) :=
        mul_le_mul (by linarith) hw (by positivity) (by positivity)
      _ < _ := by
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hn0,
          Real.rpow_two, ← Real.sqrt_eq_rpow]
        nlinarith only [mul_pos (sq_pos_of_pos hn0) (show 0 < Real.sqrt n by linarith)]

end Erdos636
