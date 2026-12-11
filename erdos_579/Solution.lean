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
# Erdos Problem 579: EHSS Octahedron-Free Linear Independent Set (delta > 1/8) (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/579.lean`
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos579

/-- The octahedron $K_{2,2,2}$: the complete tripartite graph with all three parts of
size $2$. -/
abbrev octahedron : SimpleGraph (Σ _ : Fin 3, Fin 2) :=
  completeMultipartiteGraph (fun _ : Fin 3 => Fin 2)

open scoped Classical in
/--
The partial result of Erdős, Hajnal, Sós, and Szemerédi [EHSS83]: the statement of
`erdos_579` holds whenever the edge-density coefficient exceeds $1/8$. That is, for every
$\delta > 1/8$ there is a $c > 0$ such that for all sufficiently large $n$, every
$K_{2,2,2}$-free graph $G$ on $n$ vertices with at least $\delta n^2$ edges has an independent
set of size at least $c n$.
-/
theorem erdos_579.variants.ehss_large_delta (δ : ℝ) (hδ : 1 / 8 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), octahedron.Free G →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          c * n ≤ (G.indepNum : ℝ) := by
  classical
  have hg : 0 < δ - 1 / 8 := sub_pos.mpr hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (16 / (δ - 1 / 8))
  have hkδ := (div_lt_iff₀ hg).mp hk
  have hk₀ : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    norm_num [hz] at hkδ
  let t := 2 * k + 1
  let L := 1 + k * 2 + t + (k + 1) + t * (t * 2) + k ^ t * (k + 1)
  let M := 2 * (k * L)
  have hL : 0 < L := by dsimp only [L]; omega
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨1 / (M : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  intro G hfree he
  let a := G.indepNum
  by_contra! bad
  have ha : (a : ℝ) < n / (M : ℝ) := by
    simpa [a, div_eq_mul_inv, mul_comm] using bad
  have ha' : a * M < n := by
    exact_mod_cast (lt_div_iff₀ (show 0 < (M : ℝ) by exact_mod_cast hM)).mp ha
  let r := n / k + 1
  have hr : 0 < r := Nat.succ_pos (n / k)
  have hkn : k ≤ n := by
    have hkL : k ≤ k * L := by
      simpa using Nat.mul_le_mul_left k (show 1 ≤ L from hL)
    dsimp only [M] at hn
    omega
  have hnkr : n < k * r := by
    have := Nat.mod_lt n hk₀
    have := Nat.mod_add_div n k
    dsimp only [r]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hkr : k * r ≤ 2 * n := by
    have hh : k * (n / k) ≤ n := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self n k
    dsimp only [r]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have budget : L * (a + 1) < r := by
    have h₁ : 2 * (k * L * a) < n := by
      simpa [M, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using ha'
    have h₂ : 2 * (k * L) ≤ n := hn
    have h₃ : k * (L * (a + 1)) ≤ n := by
      rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      omega
    by_contra! h
    have := Nat.mul_le_mul_left k h
    omega
  have room : k * (2 * a) < r ∧ t + (k + 1) * a < r ∧
      t * (t * (2 * a)) < r ∧ k ^ t * ((k + 1) * a) < r := by
    dsimp only [L] at budget
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at budget ⊢
    omega
  let nb (X : Finset (Fin n)) (v : Fin n) := X.filter (G.Adj v)
  let N (v : Fin n) := nb Finset.univ v
  have subN (X : Finset (Fin n)) (v : Fin n) : nb X v ⊆ X :=
    Finset.filter_subset _ _
  have sz (X : Finset (Fin n)) : X.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ X)
  have unionBound (I : Finset (Fin n)) (F : Fin n → Finset (Fin n)) (d : ℕ)
      (h : ∀ i ∈ I, (F i).card ≤ d) : (I.biUnion F).card ≤ I.card * d := by
    calc
      _ ≤ I.sum (fun i => (F i).card) := by apply Finset.card_biUnion_le
      _ ≤ I.sum (fun _ => d) := Finset.sum_le_sum h
      _ = _ := by simp
  have four {u v x y : Fin n} (e : u ≠ v) (e' : x ≠ y)
      (ux : G.Adj u x) (uy : G.Adj u y) (vx : G.Adj v x) (vy : G.Adj v y) :
      ((N u ∩ N v) ∩ (N x ∩ N y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra epq
    simp only [N, nb, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨⟨up, vp⟩, xp, yp⟩ := hp
    obtain ⟨⟨uq, vq⟩, xq, yq⟩ := hq
    let f : Fin 3 → Fin 2 → Fin n := ![![u, v], ![x, y], ![p, q]]
    have inj (i : Fin 3) : Function.Injective (f i) := by
      intro j l h
      fin_cases i <;> fin_cases j <;> fin_cases l <;> first
      | rfl
      | exact (e h).elim
      | exact (e h.symm).elim
      | exact (e' h).elim
      | exact (e' h.symm).elim
      | exact (epq h).elim
      | exact (epq h.symm).elim
    have adj (i j : Fin 3) (h : i ≠ j) (l m : Fin 2) : G.Adj (f i l) (f j m) := by
      fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
      · fin_cases l <;> fin_cases m <;> first | exact ux | exact uy | exact vx | exact vy
      · fin_cases l <;> fin_cases m <;> first | exact up | exact uq | exact vp | exact vq
      · fin_cases l <;> fin_cases m <;> first
        | exact ux.symm | exact uy.symm | exact vx.symm | exact vy.symm
      · fin_cases l <;> fin_cases m <;> first | exact xp | exact xq | exact yp | exact yq
      · fin_cases l <;> fin_cases m <;> first
        | exact up.symm | exact uq.symm | exact vp.symm | exact vq.symm
      · fin_cases l <;> fin_cases m <;> first
        | exact xp.symm | exact xq.symm | exact yp.symm | exact yq.symm
    let F : (Σ _ : Fin 3, Fin 2) → Fin n := fun z => f z.1 z.2
    have hF : Function.Injective F := by
      rintro ⟨i, l⟩ ⟨j, m⟩ h
      by_cases hij : i = j
      · subst j
        exact congrArg (Sigma.mk i) (inj i h)
      · exact ((adj i j hij l m).ne h).elim
    have hm : ∀ ⦃z w⦄, octahedron.Adj z w → G.Adj (F z) (F w) := by
      intro z w h
      exact adj z.1 w.1 h z.2 w.2
    apply hfree
    first
    | exact ⟨⟨F, fun {z w} h => @hm z w h⟩, fun {z w} h => @hF z w h⟩
    | exact ⟨⟨⟨F, fun {z w} h => @hm z w h⟩, @hF⟩⟩
    | exact ⟨⟨⟨F, @hF⟩, fun {z w} h => @hm z w h⟩⟩
    | exact ⟨⟨F, @hF, @hm⟩⟩
    | exact ⟨⟨F, @hm, @hF⟩⟩
    | exact ⟨⟨F, @hF⟩, @hm⟩
  have low (X : Finset (Fin n)) (d : ℕ) (hd : ∀ v ∈ X, (nb X v).card ≤ d) :
      X.card ≤ (d + 1) * a := by
    let P (I : Finset (Fin n)) := ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v
    let C := X.powerset.filter P
    have hC : C.Nonempty := ⟨∅, by simp [C, P]⟩
    obtain ⟨I, hiC, hmax⟩ := C.exists_max_image Finset.card hC
    obtain ⟨hIX, hi⟩ := Finset.mem_filter.mp hiC
    have hsub := Finset.mem_powerset.mp hIX
    have hind : G.IsIndepSet (I : Set (Fin n)) := by
      intro u hu v hv huv
      first
      | exact hi u hu v hv
      | exact ⟨huv, hi u hu v hv⟩
      | exact ⟨hi u hu v hv, huv⟩
      | exact hi u hu v hv huv
    have hIa : I.card ≤ a := by
      change I.card ≤ G.indepNum
      first
      | exact hind.card_le_indepNum
      | exact G.card_le_indepNum hind
      | have hN : G.IsNIndepSet I.card I := by
          constructor <;> first | exact hind | rfl
        first
        | exact hN.le_indepNum
        | exact hN.card_le_indepNum
        | change I.card ≤ sSup {m : ℕ | ∃ J : Finset (Fin n), G.IsNIndepSet m J}
          refine le_csSup ?_ ⟨I, hN⟩
          refine ⟨n, ?_⟩
          rintro m ⟨J, hJ⟩
          have hc : J.card = m := by
            first | exact hJ.card_eq | exact hJ.2 | exact hJ.1 | exact hJ.2.symm
          simpa only [hc] using sz J
      | change I.card ≤ sSup (Finset.card '' {J : Finset (Fin n) | G.IsIndepSet (J : Set (Fin n))})
        refine le_csSup ?_ ⟨I, hind, rfl⟩
        refine ⟨n, ?_⟩
        rintro m ⟨J, _, rfl⟩
        exact sz J
    have cover : X ⊆ I.biUnion (fun y => insert y (nb X y)) := by
      intro v hv
      by_contra hh
      have avoid (y) (hy : y ∈ I) : v ∉ insert y (nb X y) :=
        fun h => hh (Finset.mem_biUnion.mpr ⟨y, hy, h⟩)
      have hvI : v ∉ I := fun h => avoid v h (by simp)
      have hnbr (y) (hy : y ∈ I) : ¬ G.Adj y v :=
        fun h => avoid y hy (by simp [nb, hv, h])
      have hnew : P (insert v I) := by
        intro y hy z hz
        rcases Finset.mem_insert.mp hy with ey | hy <;> rcases Finset.mem_insert.mp hz with ez | hz
        · subst y; subst z; simp
        · subst y; exact fun h => hnbr z hz h.symm
        · subst z; exact hnbr y hy
        · exact hi y hy z hz
      have hs : insert v I ⊆ X := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hv
        · exact hsub hy
      have hh' := hmax (insert v I) (show insert v I ∈ C from
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hnew⟩)
      rw [Finset.card_insert_of_notMem hvI] at hh'
      omega
    calc
      X.card ≤ _ := Finset.card_le_card cover
      _ ≤ I.card * (d + 1) := unionBound _ _ _ (by
        intro v hv
        have hz : v ∉ nb X v := by simp [nb]
        rw [Finset.card_insert_of_notMem hz]
        exact Nat.add_le_add_right (hd v (hsub hv)) 1)
      _ ≤ (d + 1) * a := by
        rw [Nat.mul_comm I.card]
        exact Nat.mul_le_mul_left _ hIa
  have triple {u v b : Fin n} (e : u ≠ v) (bu : G.Adj b u) (bv : G.Adj b v) :
      ((N u ∩ N v) ∩ N b).card ≤ 2 * a := by
    apply low _ 1
    intro z hz
    obtain ⟨⟨uz, vz⟩, bz⟩ : (G.Adj u z ∧ G.Adj v z) ∧ G.Adj b z := by
      simpa only [N, nb, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] using hz
    refine le_trans (Finset.card_le_card ?_) (four e bz.ne bu.symm uz bv.symm vz)
    intro w hw
    simpa only [N, nb, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      and_assoc] using hw
  have cap (P : Finset (Fin n)) :
      (Finset.univ.filter fun x => P.card + 2 * r < 2 * (nb P x).card).card ≤ (k + 1) * a := by
    let X := Finset.univ.filter fun x => P.card + 2 * r < 2 * (nb P x).card
    apply low X k
    intro u hu
    by_contra! hdeg
    obtain ⟨W, hWs, hW⟩ : ∃ W ⊆ nb X u, W.card = k := by
      apply Finset.exists_subset_card_eq
      omega
    let F (j : Fin n) := nb P u ∩ nb P j
    have large (j) (hj : j ∈ W) : 2 * r < (F j).card := by
      have h₁ := (Finset.mem_filter.mp hu).2
      have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (hWs hj)).1).2
      have h₃ := Finset.card_union_add_card_inter (nb P u) (nb P j)
      have h₄ := Finset.card_le_card (Finset.union_subset (subN P u) (subN P j))
      dsimp only [F]
      omega
    have pair (j) (hj : j ∈ W) (l) (hl : l ∈ W) (e : j ≠ l) :
        (F j ∩ F l).card ≤ 2 * a := by
      refine le_trans (Finset.card_le_card ?_)
        (triple e (Finset.mem_filter.mp (hWs hj)).2 (Finset.mem_filter.mp (hWs hl)).2)
      intro w hw
      simp only [F, N, nb, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      tauto
    have pack (J : Finset (Fin n)) (hJ : J ⊆ W) : J.card * r ≤ (J.biUnion F).card := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert j J hj ih =>
        have hjW : j ∈ W := hJ (by simp)
        have hJW : J ⊆ W := by intro l hl; exact hJ (by simp [hl])
        have h₁ : (F j ∩ J.biUnion F).card ≤ k * (2 * a) := by
          calc
            _ ≤ (J.biUnion fun l => F j ∩ F l).card := Finset.card_le_card (by
              intro w hw
              obtain ⟨hwj, hwu⟩ := Finset.mem_inter.mp hw
              obtain ⟨l, hl, hwl⟩ := Finset.mem_biUnion.mp hwu
              exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_inter.mpr ⟨hwj, hwl⟩⟩)
            _ ≤ J.card * (2 * a) := unionBound _ _ _ (by
              intro l hl
              exact pair j hjW l (hJW hl) (by rintro rfl; exact hj hl))
            _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card hJW).trans hW.le)
        have h₂ := Finset.card_union_add_card_inter (F j) (J.biUnion F)
        have h₃ := ih hJW
        have h₄ := large j hjW
        have h₅ := room.1
        simp only [Finset.card_insert_of_notMem hj, Finset.biUnion_insert, Nat.succ_mul]
        omega
    have hp := pack W (by intro v hv; exact hv)
    rw [hW] at hp
    have := sz (W.biUnion F)
    omega
  let E (X Y : Finset (Fin n)) := X.sum fun v => (nb Y v).card
  have count (X : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
      (X.filter P).card = X.sum (fun x => if P x then 1 else 0) := by
    first
    | calc
        (X.filter P).card = (X.filter P).sum (fun _ => (1 : ℕ)) := by simp
        _ = _ := by rw [Finset.sum_filter]
    | induction X using Finset.induction_on with
      | empty => simp
      | @insert x X hx ih =>
        have hz : x ∉ X.filter P := fun h => hx (Finset.mem_filter.mp h).1
        by_cases h : P x
        · simp only [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem hz,
            Finset.sum_insert hx, ih] <;> omega
        · simp only [Finset.filter_insert, if_neg h, Finset.sum_insert hx, Nat.zero_add, ih]
  have swap (X Y : Finset (Fin n)) : E X Y = E Y X := by
    simp only [E, nb, count]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxy : G.Adj x y
    · simp [hxy, hxy.symm]
    · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      simp [hxy, hyx]
  have total : E Finset.univ Finset.univ = 2 * G.edgeFinset.card := by
    have hd (v : Fin n) : (nb Finset.univ v).card = G.degree v := by
      have hh : nb Finset.univ v = G.neighborFinset v := by ext w; simp [nb]
      rw [hh] <;> first | rfl | exact G.card_neighborFinset_eq_degree v
    simpa only [E, hd] using G.sum_degrees_eq_twice_card_edges
  have remove {X : Finset (Fin n)} {v} (hv : v ∉ X) :
      E (insert v X) (insert v X) = 2 * (nb (insert v X) v).card + E X X := by
    have ins (Y : Finset (Fin n)) : E (insert v X) Y = (nb Y v).card + E X Y := by
      simp only [E, Finset.sum_insert hv]
    have self : nb (insert v X) v = nb X v := by simp [nb, Finset.filter_insert]
    rw [ins (insert v X), swap X (insert v X), ins X, self]
    omega
  let score (X : Finset (Fin n)) : ℝ :=
    4 * (E X X : ℝ) - (X.card : ℝ) * ((X.card : ℝ) + 1 + 16 * (r : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have rate : 8 * (r : ℝ) < (δ - 1 / 8) * (n : ℝ) := by
    have hh : (k : ℝ) * (r : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hkr
    nlinarith only [mul_lt_mul_of_pos_right hkδ hrR, mul_le_mul_of_nonneg_left hh hg.le]
  have topScore : 0 < score Finset.univ := by
    dsimp only [score]
    rw [total, Finset.card_univ, Fintype.card_fin]
    push_cast
    have h₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r from hr)
    nlinarith only [he, mul_lt_mul_of_pos_right rate hnR, mul_le_mul_of_nonneg_right h₁ hnR.le, hnR]
  obtain ⟨S, _, hmax⟩ := (Finset.univ : Finset (Finset (Fin n))).exists_max_image score
    Finset.univ_nonempty
  have hS : S.Nonempty := by
    by_contra h
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    have hh := topScore.trans_le (hmax Finset.univ (by simp))
    simp [hz, score, E] at hh
  have mind (v) (hv : v ∈ S) : S.card + 8 * r ≤ 4 * (nb S v).card := by
    have hv' : v ∉ S.erase v := by simp
    have hh := remove hv'
    rw [Finset.insert_erase hv] at hh
    have hc : S.card = (S.erase v).card + 1 := by
      simpa only [Finset.insert_erase hv] using Finset.card_insert_of_notMem hv'
    have hhR : (E S S : ℝ) = 2 * ((nb S v).card : ℝ) + (E (S.erase v) (S.erase v) : ℝ) := by
      exact_mod_cast hh
    have hcR : (S.card : ℝ) = ((S.erase v).card : ℝ) + 1 := by exact_mod_cast hc
    have hm := hmax (S.erase v) (by simp)
    dsimp only [score] at hm
    rw [hhR, hcR] at hm
    exact_mod_cast (show (S.card : ℝ) + 8 * (r : ℝ) ≤ 4 * ((nb S v).card : ℝ) by
      rw [hcR]
      nlinarith only [hm])
  have hrs : r < S.card := by
    obtain ⟨v, hv⟩ := hS
    have := mind v hv
    have := Finset.card_le_card (subN S v)
    omega
  have parts (U : Finset (Fin n)) (hu : U ⊆ S) (v) :
      (nb (S \ U) v).card + (nb U v).card = (nb S v).card := by
    have hsub : nb U v ⊆ nb S v := by
      intro w hw
      obtain ⟨hw, e⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hu hw, e⟩
    have hh : nb (S \ U) v = nb S v \ nb U v := by
      ext w
      simp only [nb, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [hh]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have pick (B Z : Finset (Fin n)) (hB : B ⊆ S) (hZ : Z.card ≤ r) :
      ∃ x ∈ S \ Z, B.card ≤ k * (nb B x).card := by
    let X := S \ Z
    have hX : X.Nonempty := by
      by_contra hh
      have hs : S ⊆ Z := by
        intro v hv
        by_contra hz
        exact hh ⟨v, Finset.mem_sdiff.mpr ⟨hv, hz⟩⟩
      have := Finset.card_le_card hs
      omega
    obtain ⟨x, hx, hm⟩ := X.exists_max_image (fun y => (nb B y).card) hX
    refine ⟨x, hx, ?_⟩
    have lower (b) (hb : b ∈ B) : r ≤ (nb X b).card := by
      have hs : nb S b ⊆ nb X b ∪ Z := by
        intro v hv
        by_cases hz : v ∈ Z
        · exact Finset.mem_union_right _ hz
        · obtain ⟨hvS, e⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hz⟩, e⟩)
      have := Finset.card_le_card hs
      have := Finset.card_union_add_card_inter (nb X b) Z
      have := mind b (hB hb)
      omega
    have hprod : B.card * r ≤ (k * (nb B x).card) * r := by
      calc
        B.card * r = B.sum (fun _ => r) := by simp
        _ ≤ E B X := Finset.sum_le_sum lower
        _ = E X B := swap _ _
        _ ≤ X.sum (fun _ => (nb B x).card) := Finset.sum_le_sum hm
        _ = X.card * (nb B x).card := by simp
        _ ≤ (k * r) * (nb B x).card := Nat.mul_le_mul_right _ ((sz X).trans hnkr.le)
        _ = _ := by ring
    by_contra! hh
    have := Nat.mul_lt_mul_of_pos_right hh hr
    omega
  let D (A : Finset (Fin n)) := S.filter fun v => 2 ≤ (nb A v).card
  let weight (A : Finset (Fin n)) := S.sum fun v => min 2 (nb A v).card
  have dsub (A) : D A ⊆ S := Finset.filter_subset _ _
  have weight_le (A) : weight A ≤ 2 * n := by
    calc
      _ ≤ S.sum (fun _ => 2) := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
      _ ≤ _ := by simpa [nsmul_eq_mul, Nat.mul_comm] using Nat.mul_le_mul_left 2 (sz S)
  have gain (A) (x) (hx : x ∉ A) :
      weight (insert x A) = weight A + (nb (S \ D A) x).card := by
    have hh : nb (S \ D A) x = S.filter (fun v => G.Adj x v ∧ (nb A v).card < 2) := by
      ext v
      by_cases hv : v ∈ S <;> simp [D, nb, hv, and_comm, not_le]
    rw [hh, count S (fun v => G.Adj x v ∧ (nb A v).card < 2)]
    dsimp only [weight]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have hz : x ∉ nb A v := fun h => hx (subN A v h)
    by_cases e : G.Adj v x
    · have hi : nb (insert x A) v = insert x (nb A v) := by simp [nb, Finset.filter_insert, e]
      rw [hi, Finset.card_insert_of_notMem hz]
      by_cases h : (nb A v).card < 2
      · have h₁ : (nb A v).card + 1 ≤ 2 := h
        simp [e.symm, h, min_eq_right h.le, min_eq_right h₁]
      · have h₀ : 2 ≤ (nb A v).card := le_of_not_gt h
        have h₁ : 2 ≤ (nb A v).card + 1 := h₀.trans (Nat.le_succ _)
        simp [e.symm, h, min_eq_left h₀, min_eq_left h₁]
    · have hi : nb (insert x A) v = nb A v := by simp [nb, Finset.filter_insert, e]
      have e' : ¬ G.Adj x v := fun h => e h.symm
      simp [hi, e']
  have hit (A) (b) (hb : ∀ u ∈ A, G.Adj b u) :
      (nb (D A) b).card ≤ A.card * (A.card * (2 * a)) := by
    let F (u v : Fin n) := (N u ∩ N v) ∩ N b
    have hs : nb (D A) b ⊆ A.biUnion (fun u => (A.erase u).biUnion (F u)) := by
      intro w hw
      obtain ⟨hD, hbw⟩ := Finset.mem_filter.mp hw
      have hh := (Finset.mem_filter.mp hD).2
      obtain ⟨u, hu, v, hv, e⟩ : ∃ u ∈ nb A w, ∃ v ∈ nb A w, u ≠ v := by
        by_contra! h
        have := Finset.card_le_one.mpr h
        omega
      obtain ⟨huA, hwu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvA, hwv⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_biUnion.mpr ⟨u, huA, Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_erase.mpr ⟨e.symm, hvA⟩, ?_⟩⟩
      simpa only [F, N, nb, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        using And.intro (And.intro hwu.symm hwv.symm) hbw
    refine le_trans (Finset.card_le_card hs) ?_
    apply unionBound
    intro u hu
    calc
      _ ≤ (A.erase u).card * (2 * a) := unionBound _ _ _ (by
        intro v hv
        obtain ⟨hne, hvA⟩ := Finset.mem_erase.mp hv
        exact triple hne.symm (hb u hu) (hb v hvA))
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
  have build (i : ℕ) (hi : i ≤ t) :
      ∃ A B : Finset (Fin n), A.card = i ∧ B ⊆ S ∧ (∀ b ∈ B, ∀ u ∈ A, G.Adj b u) ∧
        S.card ≤ k ^ i * B.card ∧ i * r ≤ weight A := by
    induction i with
    | zero => exact ⟨∅, S, by simp, by intro v hv; exact hv, by simp, by simp, by simp⟩
    | succ i ih =>
      have hi' : i ≤ t := by omega
      obtain ⟨A, B, hA, hB, hBA, hsize, hw⟩ := ih hi'
      have hpow : k ^ i ≤ k ^ t := by
        first | exact Nat.pow_le_pow_right hk₀ hi' | exact pow_le_pow_right₀ hk₀ hi'
      have big : (k + 1) * a < B.card := by
        by_contra! h
        have := Nat.mul_le_mul hpow h
        have := room.2.2.2
        omega
      by_cases hD : 2 * (D A).card ≤ S.card
      · let Z := Finset.univ.filter fun x => (D A).card + 2 * r < 2 * (nb (D A) x).card
        have hz : Z.card ≤ (k + 1) * a := cap _
        have hz' : (Z ∪ A).card ≤ r := by
          have := Finset.card_union_add_card_inter Z A
          have := room.2.1
          omega
        obtain ⟨x, hx, hxB⟩ := pick B (Z ∪ A) hB hz'
        obtain ⟨hxS, hxZ⟩ := Finset.mem_sdiff.mp hx
        have hxA : x ∉ A := fun h => hxZ (Finset.mem_union_right _ h)
        have hxd : 2 * (nb (D A) x).card ≤ (D A).card + 2 * r := by
          by_contra! h
          exact hxZ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        refine ⟨insert x A, nb B x, by simp [hxA, hA], ?_, ?_, ?_, ?_⟩
        · intro v hv
          exact hB (subN B x hv)
        · intro b hb u hu
          obtain ⟨hb', hxb⟩ := Finset.mem_filter.mp hb
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hxb.symm
          · exact hBA b hb' u hu
        · calc
            S.card ≤ k ^ i * B.card := hsize
            _ ≤ k ^ i * (k * (nb B x).card) := Nat.mul_le_mul_left _ hxB
            _ = _ := by rw [pow_succ, Nat.mul_assoc]
        · have := mind x hxS
          have := parts (D A) (dsub A) x
          rw [Nat.succ_mul, gain A x hxA]
          omega
      · exfalso
        let P := S \ D A
        obtain ⟨b, hb, hp⟩ : ∃ b ∈ B, 2 * (nb P b).card ≤ P.card + 2 * r := by
          by_contra! h
          have hs : B ⊆ Finset.univ.filter (fun x => P.card + 2 * r < 2 * (nb P x).card) := by
            intro b hb
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h b hb⟩
          have := (Finset.card_le_card hs).trans (cap P)
          omega
        have hl := hit A b (hBA b hb)
        have hAt : A.card ≤ t := by omega
        have lim := lt_of_le_of_lt
          (Nat.mul_le_mul hAt (Nat.mul_le_mul_right (2 * a) hAt)) room.2.2.1
        have hc : P.card + (D A).card = S.card := Finset.card_sdiff_add_card_eq_card (dsub A)
        have hd : (nb P b).card + (nb (D A) b).card = (nb S b).card := parts _ (dsub A) _
        have := mind b (hB hb)
        omega
  obtain ⟨A, _, _, _, _, _, h⟩ := build t le_rfl
  have := weight_le A
  have ht : t * r = 2 * (k * r) + r := by dsimp only [t]; ring
  omega

end Erdos579
