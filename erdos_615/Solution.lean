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
# Erdős Problem 615

A Ramsey–Turán problem of Erdős, Hajnal, Simonovits, Sós, and Szemerédi [EHSSS93]: does there
exist a constant $c > 0$ such that every graph on $n$ vertices with at least $(1/8 - c)n^2$
edges contains either a $K_4$ or an independent set on at least $n/\log n$ vertices? In the
notation of Ramsey–Turán theory this asks whether
$$\mathrm{rt}(n; 4, n/\log n) < (1/8 - c)n^2.$$

This was disproved by Fox, Loh, and Zhao [FLZ15], who showed that
$\mathrm{rt}(n; 4, ne^{-f(n)}) \geq (1/8 - o(1))n^2$ whenever
$f(n) = o(\sqrt{\log n/\log\log n})$. In the other direction Sudakov [Su03] had shown that
$\mathrm{rt}(n; 4, ne^{-f(n)}) = o(n^2)$ whenever $f(n)/\sqrt{\log n} \to \infty$.

*References:*
* [erdosproblems.com/615](https://www.erdosproblems.com/615)
* [EHSSS93] Erdős, P., Hajnal, A., Simonovits, M., Sós, V. T., and Szemerédi, E.,
  *Turán-Ramsey theorems and simple asymptotically extremal structures*. Combinatorica 13
  (1993), 31--56.
* [Su03] Sudakov, B., *A few remarks on Ramsey-Turán-type problems*. J. Combin. Theory Ser. B
  88 (2003), 99--106.
* [FLZ15] Fox, J., Loh, P.-S., and Zhao, Y., *The critical window for the classical
  Ramsey-Turán problem*. Combinatorica 35 (2015), 435--476.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos615

open scoped Classical in
/--
The complementary result of Sudakov [Su03]: if $f(n)/\sqrt{\log n} \to \infty$ then
$\mathrm{rt}(n; 4, ne^{-f(n)}) = o(n^2)$; that is, for every $\epsilon > 0$ and all
sufficiently large $n$, every $K_4$-free graph on $n$ vertices with independence number at
most $ne^{-f(n)}$ has at most $\epsilon n^2$ edges.
-/
theorem erdos_615.variants.sudakov (f : ℕ → ℝ)
    (hf : Tendsto (fun n : ℕ => f n / Real.sqrt (Real.log n)) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        (G.indepNum : ℝ) ≤ n * Real.exp (-f n) →
        (G.edgeFinset.card : ℝ) ≤ ε * n ^ 2 := by
  classical
  let C : ℝ := 2 + |Real.log 2| + 3 * |Real.log ε|
  filter_upwards [hf.eventually_ge_atTop C, eventually_ge_atTop (3 : ℕ)] with n hfC hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]
    linarith [Real.exp_one_lt_d9]
  let x := Real.sqrt (Real.log n)
  let t := Nat.ceil x
  have hx : 1 ≤ x := by simpa [x] using Real.sqrt_le_sqrt hl
  have hx0 : 0 ≤ x := by linarith
  have hsq : x ^ 2 = Real.log n := Real.sq_sqrt (by linarith)
  have ht : x ≤ (t : ℝ) := Nat.le_ceil _
  have ht' : (t : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
  have hfx : C * x ≤ f n := (le_div_iff₀ (by linarith : 0 < x)).mp hfC
  dsimp only [C] at hfx
  have h₂ : 2 * x ≤ f n := by
    nlinarith only [hfx, mul_nonneg (abs_nonneg (Real.log 2)) hx0,
      mul_nonneg (abs_nonneg (Real.log ε)) hx0]
  have hp : 2 * Real.log n ≤ (t : ℝ) * f n := calc
    _ = x * (2 * x) := by
      rw [← hsq]
      ring
    _ ≤ _ := mul_le_mul ht h₂ (by linarith) (by positivity)
  have hlog : Real.log 2 - ((t : ℝ) + 1) * Real.log ε ≤ f n := by
    nlinarith only [hfx, hx, le_abs_self (Real.log 2),
      mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg (Real.log 2)),
      mul_nonneg (show 0 ≤ 3 * x - ((t : ℝ) + 1) by linarith only [hx, ht'])
        (abs_nonneg (Real.log ε)),
      mul_le_mul_of_nonneg_left (neg_le_abs (Real.log ε))
        (show 0 ≤ (t : ℝ) + 1 by positivity)]
  have expPow (k : ℕ) (z : ℝ) : Real.exp ((k : ℝ) * z) = (Real.exp z) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp [Nat.cast_succ, add_mul, Real.exp_add, ih, pow_succ]
  have htail : (n : ℝ) ^ 2 * Real.exp (-f n) ^ t ≤ 1 := calc
    _ = Real.exp (2 * Real.log n + (t : ℝ) * (-f n)) := by
      simp only [Real.exp_add, expPow t (-f n), two_mul, Real.exp_log hnpos, pow_two]
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith only [hp])
    _ = 1 := Real.exp_zero
  have hmain : 2 * Real.exp (-f n) ≤ ε ^ (t + 1) := calc
    _ = Real.exp (Real.log 2 - f n) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (((t + 1 : ℕ) : ℝ) * Real.log ε) := Real.exp_le_exp.mpr (by
      push_cast
      linarith only [hlog])
    _ = _ := by rw [expPow, Real.exp_log hε]
  intro G hG hα
  by_contra! he
  let V : Finset (Fin n) := Finset.univ
  let N (v : Fin n) (s : Finset (Fin n)) := s.filter (fun u => G.Adj u v)
  let E (s : Finset (Fin n)) := (s.product s).filter (fun p => G.Adj p.1 p.2)
  have no4 {a b c d : Fin n} (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
      (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
    apply hG {a, b, c, d}
    constructor
    · simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      grind only [SimpleGraph.adj_comm]
    · have ne {u v : Fin n} (h : G.Adj u v) : u ≠ v := by
        rintro rfl
        simp at h
      simp [ne ab, ne ac, ne ad, ne bc, ne bd, ne cd]
  have codeg {a b : Fin n} (ab : G.Adj a b) {s : Finset (Fin n)}
      (hs : ∀ v ∈ s, G.Adj a v ∧ G.Adj b v) : s.card ≤ G.indepNum := by
    have bad {u v : Fin n} (hu : u ∈ s) (hv : v ∈ s) : ¬ G.Adj u v := fun e =>
      no4 ab (hs u hu).1 (hs v hv).1 (hs u hu).2 (hs v hv).2 e
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe]
    grind
  have count {β : Type} (s : Finset β) (p : β → Fin n → Prop) (w : β → ℕ) :
      (V.sum fun v => (s.filter (fun a => p a v)).sum w) =
        s.sum (fun a => (V.filter (p a)).card * w a) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]
    simp
  have degree' (v : Fin n) : (V.filter (G.Adj v)).card = G.degree v := by
    have h : V.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp [V]
    simp only [h, SimpleGraph.card_neighborFinset_eq_degree]
  have edgeStep (s : Finset (Fin n)) :
      (V.sum fun v => (E (N v s)).card) ≤ G.indepNum * (E s).card := by
    have hcount := count (E s) (fun p v => G.Adj p.1 v ∧ G.Adj p.2 v) (fun _ => 1)
    simp at hcount
    refine le_trans (le_of_eq (Eq.trans ?_ hcount)) ?_
    · refine Finset.sum_congr rfl fun v _ => ?_
      apply congrArg Finset.card
      apply Finset.ext
      rintro ⟨a, b⟩
      have memProd (A B : Finset (Fin n)) :
          (a, b) ∈ A.product B ↔ a ∈ A ∧ b ∈ B := Finset.mem_product
      simp only [E, N, Finset.mem_filter, memProd] <;> tauto
    · calc
        _ ≤ (E s).sum (fun _ => G.indepNum) := by
          refine Finset.sum_le_sum fun p hp' => ?_
          have hab : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp').2
          apply codeg hab
          intro v hv
          simp only [Finset.mem_filter] at hv
          exact hv.2
        _ = _ := by simp [mul_comm]
  have moment (k : ℕ) (s : Finset (Fin n)) :
      (s.sum fun v => G.degree v ^ k) ≤
        G.indepNum * n ^ k + n * G.indepNum ^ k * (E s).card := by
    induction k generalizing s with
    | zero =>
      suffices s.card ≤ G.indepNum + n * (E s).card by simpa using this
      by_cases hs : (E s).Nonempty
      · have h₁ : 1 ≤ (E s).card := Finset.card_pos.mpr hs
        have h₂' : s.card ≤ n := by simpa using s.card_le_univ
        have h₃ : n ≤ n * (E s).card := by simpa using Nat.mul_le_mul_left n h₁
        omega
      · have hi : G.IsIndepSet (s : Set (Fin n)) := by
          have hh {u v : Fin n} (hu : u ∈ s) (hv : v ∈ s) : ¬ G.Adj u v := fun e =>
            hs ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, e⟩⟩
          simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe]
          grind
        have hi' : s.card ≤ G.indepNum := SimpleGraph.IsIndepSet.card_le_indepNum hi
        omega
    | succ k ih =>
      calc
        _ = V.sum (fun v => (N v s).sum (fun u => G.degree u ^ k)) := by
          simpa only [N, degree', pow_succ'] using
            (count s (fun u v => G.Adj u v) (fun u => G.degree u ^ k)).symm
        _ ≤ V.sum (fun v => G.indepNum * n ^ k + n * G.indepNum ^ k * (E (N v s)).card) :=
          Finset.sum_le_sum fun v _ => ih (N v s)
        _ = n * (G.indepNum * n ^ k) +
            n * G.indepNum ^ k * (V.sum fun v => (E (N v s)).card) := by
          simp [V, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ n * (G.indepNum * n ^ k) + n * G.indepNum ^ k * (G.indepNum * (E s).card) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (edgeStep s)) _
        _ = _ := by
          simp only [pow_succ]
          ring
  have ec : (E V).card ≤ n ^ 2 := calc
    _ ≤ (V.product V).card := Finset.card_filter_le _ _
    _ = _ := by simp [V, pow_two]
  have upper : (V.sum fun v => (G.degree v : ℝ) ^ (t + 1)) ≤
      (G.indepNum : ℝ) * (n : ℝ) ^ (t + 1) + (n : ℝ) ^ 3 * (G.indepNum : ℝ) ^ (t + 1) := by
    have reorder (z : ℕ) : n * z * n ^ 2 = n ^ 3 * z := by ring
    have h' : (V.sum fun v => G.degree v ^ (t + 1)) ≤
        G.indepNum * n ^ (t + 1) + n ^ 3 * G.indepNum ^ (t + 1) := calc
      _ ≤ G.indepNum * n ^ (t + 1) + n * G.indepNum ^ (t + 1) * (E V).card :=
        moment (t + 1) V
      _ ≤ G.indepNum * n ^ (t + 1) + n * G.indepNum ^ (t + 1) * n ^ 2 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ec) _
      _ = _ := by rw [reorder (G.indepNum ^ (t + 1))]
    exact_mod_cast h'
  have degrees : (V.sum fun v => (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have weight (v : Fin n) : (ε * n) ^ t * ((G.degree v : ℝ) - ε * n) ≤
      (G.degree v : ℝ) ^ (t + 1) := by
    by_cases hv : ε * (n : ℝ) ≤ (G.degree v : ℝ)
    · rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hv t)
        (sub_le_self _ (by positivity)) (sub_nonneg.mpr hv) (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (le_of_not_ge hv))).trans (by positivity)
  have sumConst : (V.sum fun _ => ε * (n : ℝ)) = ε * (n : ℝ) ^ 2 := by
    have hV : V.card = n := by simp [V]
    rw [Finset.sum_const, hV, nsmul_eq_mul]
    ring
  have lower : (V.sum fun v => (ε * (n : ℝ)) ^ t * ((G.degree v : ℝ) - ε * n)) ≤
      V.sum (fun v => (G.degree v : ℝ) ^ (t + 1)) :=
    Finset.sum_le_sum fun v _ => weight v
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, degrees, sumConst] at lower
  have he' : ε * (n : ℝ) ^ 2 < (G.edgeFinset.card : ℝ) := by
    simpa only [Nat.cast_pow] using he
  have hs : ε * (n : ℝ) ^ 2 < 2 * (G.edgeFinset.card : ℝ) - ε * (n : ℝ) ^ 2 := by
    linarith only [he']
  have hbad := (mul_lt_mul_of_pos_left hs (show 0 < (ε * (n : ℝ)) ^ t by positivity)).trans_le
    (lower.trans upper)
  have bound : (n : ℝ) ^ 2 * (G.indepNum : ℝ) ^ t ≤ (n : ℝ) ^ t := calc
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * Real.exp (-f n)) ^ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hα t) (by positivity)
    _ = (n : ℝ) ^ t * ((n : ℝ) ^ 2 * Real.exp (-f n) ^ t) := by
      rw [mul_pow]
      ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left htail (show 0 ≤ (n : ℝ) ^ t by positivity)
  have ha := mul_le_mul_of_nonneg_right bound (show 0 ≤ (n : ℝ) * G.indepNum by positivity)
  have hb : 2 * (G.indepNum : ℝ) ≤ (n : ℝ) * ε ^ (t + 1) := by
    nlinarith only [hα, mul_le_mul_of_nonneg_left hmain hnpos.le]
  have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ (n : ℝ) ^ (t + 1) by positivity)
  simp only [pow_succ, mul_pow] at hbad hc
  nlinarith only [ha, hc, hbad]

/--
A sanity check for `erdos_615`: the empty graph on $n \geq 3$ vertices contains an independent
set on at least $n/\log n$ vertices (namely the whole vertex set), so it satisfies the
conclusion of the implication in the problem statement.
-/
theorem erdos_615.variants.test_bot (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) / Real.log n ≤ (⊥ : SimpleGraph (Fin n)).indepNum := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    calc Real.exp 1 ≤ 3 := by
          have := Real.exp_one_lt_d9
          linarith
      _ ≤ n := hn'
  have h2 : (n : ℝ) / Real.log n ≤ n := div_le_self (by positivity) h1
  have h3 : (Finset.univ : Finset (Fin n)).card ≤ (⊥ : SimpleGraph (Fin n)).indepNum :=
    SimpleGraph.IsIndepSet.card_le_indepNum (by simp [SimpleGraph.isIndepSet_iff, Set.Pairwise])
  have h4 : (n : ℝ) ≤ (⊥ : SimpleGraph (Fin n)).indepNum := by exact_mod_cast by simpa using h3
  exact h2.trans h4

end Erdos615
