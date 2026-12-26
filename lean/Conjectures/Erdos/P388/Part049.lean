import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.EvenFibers
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
import Conjectures.Erdos.P388.Part033
import Conjectures.Erdos.P388.Part036
import Conjectures.Erdos.P388.Part037
import Conjectures.Erdos.P388.Part038
import Conjectures.Erdos.P388.Part041
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.LabelHermite
section FileLabelHermite
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

variable {K σ V N U : Type} [Field K] {k j : ℕ}

open Polynomial in
theorem hermite {d : Finset K} {a : K} (ha : a ∈ d) (k i : ℕ) :
    ∃ f : K[X], f.natDegree < d.card * (k+1) ∧
      ∀ b ∈ d, (X-C b)^(k+1) ∣ f - (if a = b then (X-C b)^i else 0) := by
  let g := fun b : K => (X-C b)^(k+1)
  let P := ∏ b ∈ d.erase a, g b
  let Q := ∏ b ∈ d, g b
  have hcop : IsCoprime P (g a) := by
    apply IsCoprime.prod_left
    intro b hb
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1).isUnit).pow
  obtain ⟨r,s,h⟩ := hcop
  let F := (X-C a)^i * (r*P)
  have hmon (b : K) : (g b).Monic := (monic_X_sub_C b).pow _
  have hm : Q.Monic := monic_prod_of_monic _ _ fun b _ => hmon b
  have hdeg : Q.natDegree = d.card * (k+1) := by
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun b _ => hmon b)]
    simp [g,natDegree_pow]
  have hne : Q ≠ 1 := by
    intro hx
    have hd := Finset.card_pos.mpr (show d.Nonempty from ⟨a,ha⟩)
    have hpos : 0 < d.card * (k+1) := by positivity
    rw [← hdeg,hx,natDegree_one] at hpos
    omega
  refine ⟨F %ₘ Q, (natDegree_modByMonic_lt F hm hne).trans_eq hdeg, ?_⟩
  intro b hb
  have hg : g b ∣ Q := Finset.dvd_prod_of_mem g hb
  have hrest := hg.trans (dvd_modByMonic_sub F Q)
  have h₀ : g b ∣ F - (if a = b then (X-C b)^i else 0) := by
    by_cases he : a = b
    · subst b
      rw [ite_eq_left rfl]
      refine ⟨-(X-C a)^i*s, ?_⟩
      unfold F
      rw [show r*P = 1-s*g a by rw [eq_sub_iff_add_eq,h]]
      ring
    · rw [ite_eq_right he,sub_zero]
      exact (Finset.dvd_prod_of_mem g (Finset.mem_erase.mpr ⟨Ne.symm he,hb⟩)).trans
        ((dvd_mul_left P r).trans (dvd_mul_left (r*P) _))
  simpa only [sub_add_sub_cancel] using dvd_add hrest h₀

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

def subAxis (Z : MvPolynomial σ K) := Polynomial.eval₂RingHom (C (σ := σ) (R := K)) Z

lemma subAxis_X (Z : MvPolynomial σ K) : subAxis Z Polynomial.X = Z :=
  Polynomial.eval₂_X ..

lemma subAxis_C (Z : MvPolynomial σ K) (b : K) :
    subAxis Z (Polynomial.C b) = C b := Polynomial.eval₂_C ..

lemma subAxis_lin (Z : MvPolynomial σ K) {f : Polynomial K} (hf : f.natDegree < j) :
    subAxis Z f = lin (fun i : Fin j => f.coeff i.val) (fun i => Z ^ i.val) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
  rw [map_sum]
  unfold lin
  simp only [map_mul, map_pow, subAxis_C, subAxis_X]
  rw [← Fin.sum_univ_eq_sum_range]

lemma agree_axis {f g : Polynomial K} (x : σ → K) (Z : MvPolynomial σ K)
    (hd : (Polynomial.X-Polynomial.C (eval x Z))^(k+1) ∣ f-g) :
    Agree k (translate x (subAxis Z f)) (translate x (subAxis Z g)) := by
  intro o
  obtain ⟨H,hH⟩ := hd
  rw [← sub_eq_zero, ← coeff_sub_apply, ← map_sub, ← map_sub, hH,
    map_mul,map_pow,map_sub,subAxis_X,subAxis_C,map_mul,map_pow,map_sub,translate_C]
  exact Decode.coeff_pow_vanish (by simp [constantCoeff_translate]) _ o

theorem axis_select (Z : MvPolynomial σ K) {d : Finset K} {a : K} (ha : a ∈ d)
    (k i : ℕ) (hj : d.card * (k+1) ≤ j) :
    ∃ c : Fin j → K, ∀ x : σ → K, eval x Z ∈ d →
      Agree k (translate x (lin c (fun u => Z ^ u.val)))
        (if a = eval x Z then (translate x Z - C (eval x Z)) ^ i else 0) := by
  obtain ⟨f,hf,hfd⟩ := hermite ha k i
  refine ⟨fun u => f.coeff u.val, fun x hx => ?_⟩
  rw [← subAxis_lin _ (hf.trans_le hj)]
  have ht := agree_axis x Z (hfd _ hx)
  by_cases he : a = eval x Z <;> simpa [he, subAxis_X,subAxis_C] using ht

end Consecutive.Label
end
end
end FileLabelHermite

-- Runs.LabelSelectors
section FileLabelSelectors
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N U R : Type} [Field K] {k a b : ℕ}

lemma axis_jet {d : Finset K} {s : K} (hs : s ∈ d)
    (i : σ) (u : ℕ) (ha : d.card * (k+1) ≤ a) :
    ∃ c : Fin a → K, ∀ x : σ → K, x i ∈ d →
      Agree k (translate x (lin c (fun z => X i ^ z.val)))
        (atom K (Finsupp.single i u) s (x i)) := by
  obtain ⟨c,hc⟩ := axis_select (X i) hs k u ha
  refine ⟨c, fun x hx => ?_⟩
  simpa [atom, X_pow_eq_monomial] using hc x (by simpa using hx)

lemma select_axis {d : Finset K} {x : N → σ → K} (i : σ)
    (hd : ∀ n, x n i ∈ d) (hinj : Function.Injective (fun n => x n i))
    (ha : d.card * (k+1) ≤ a) (u : U → ℕ) :
    Select k x (fun _ (z : Fin a) => X i ^ z.val)
      (fun j => Finsupp.single i (u j)) := by
  intro n j
  obtain ⟨c,hc⟩ := axis_jet (hd n) i (u j) ha
  refine ⟨c, fun m => ?_⟩
  have he : x n i = x m i ↔ n = m := hinj.eq_iff
  simpa only [atom,he] using hc (x m) (hd m)

lemma lin_grid (X Y : MvPolynomial σ K) (f : Fin a → K) (g : Fin b → K) :
    lin (fun i => f i.1 * g i.2) (grid X Y) =
      lin f (fun i => X ^ i.val) * lin g (fun j => Y ^ j.val) := by
  simp only [lin,grid,Fintype.sum_prod_type,map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem select_grid {d e : Finset K} {x : N → σ → K} (i j : σ)
    (hd : ∀ n, x n i ∈ d) (he : ∀ n, x n j ∈ e)
    (hi : Function.Injective (fun n => (x n i,x n j)))
    (ha : d.card * (k+1) ≤ a) (hb : e.card * (k+1) ≤ b) (u v : U → ℕ) :
    Select k x (fun _ => grid (a := a) (b := b) (X i) (X j))
      (fun z => Finsupp.single i (u z) + Finsupp.single j (v z)) := by
  intro n z
  obtain ⟨f,hf⟩ := axis_jet (hd n) i (u z) ha
  obtain ⟨g,hg⟩ := axis_jet (he n) j (v z) hb
  refine ⟨fun t => f t.1 * g t.2, fun n' => ?_⟩
  rw [lin_grid, map_mul]
  have h := (hf (x n') (hd n')).mul (hg (x n') (he n'))
  have eq : (x n j = x n' j ∧ x n i = x n' i) ↔ n = n' :=
    ⟨fun h => hi (Prod.ext h.2 h.1), by rintro rfl; exact ⟨rfl,rfl⟩⟩
  simpa only [atom,ite_mul,mul_ite,zero_mul,mul_zero,← ite_and,eq,
    monomial_mul_monomial,one_mul] using h

theorem Select.basis [Fintype V] [Fintype R] {x : N → σ → K}
    {w : N → V → MvPolynomial σ K} {w' : N → R → MvPolynomial σ K} {z : U → σ →₀ ℕ}
    (hs : Select k x w z) (e : V → R → K)
    (he : ∀ n, w n = extend e (w' n)) :
    Select k x w' z := by
  intro n u
  obtain ⟨f,hf⟩ := hs n u
  refine ⟨fun r => ∑ i, f i * e i r, fun n' => ?_⟩
  rw [lin_lin]
  have h := hf n'
  rw [he] at h
  exact h

def ordinary (k : ℕ) (x : N → σ → K) (r : N → R → MvPolynomial σ K) :
    Matrix R (N × Mon σ k) K :=
  Matrix.of fun v p => coeff p.2.val (translate (x p.1) (r p.1 v))

theorem select_rows [Fintype R] {x : N → σ → K} {r : N → R → MvPolynomial σ K}
    (h : StackBound.HasLeftInv (ordinary k x r))
    (z : U → σ →₀ ℕ) (hz : ∀ u, (z u).degree ≤ k) :
    Select k x r z := by
  obtain ⟨Q,hQ⟩ := h
  intro n i
  refine ⟨fun v => Q (n,⟨z i,hz i⟩) v, fun n' o => ?_⟩
  rw [translate_lin]
  simp only [lin, coeff_sum_apply, coeff_C_mul_apply]
  have e := Matrix.ext_iff.mpr hQ (n,⟨z i,hz i⟩) (n',o)
  simp only [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [ordinary, Matrix.of_apply] at e
  rw [e]
  by_cases hn : n = n'
  · simp only [atom,hn,ite_true,Prod.mk.injEq,true_and,coeff_monomial_apply]
    exact if_congr (Mon.val_injective.eq_iff (a := (⟨z i,hz i⟩ : Mon σ k)) (b := o)).symm rfl rfl
  · simp [atom,hn]

end Consecutive.Label
end
end
end FileLabelSelectors

-- Runs.LabelScheme
section FileLabelScheme
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ Z K N : Type} {k a b : ℕ}

def side (k : ℕ) := k / 12 + 1

def singleSide (k : ℕ) := k / 6 + 1

abbrev Rest (Z : Type) (k : ℕ) := Mon Z (k/2)

lemma card_rest [Fintype Z] (k : ℕ) :
    Fintype.card (Rest Z k) = (k/2 + Fintype.card Z).choose (Fintype.card Z) := Mon.card

lemma side_bound (k : ℕ) : k+1 ≤ 12 * side k := by unfold side; omega

lemma single_bound (k : ℕ) : k+1 ≤ 6 * singleSide k := by unfold singleSide; omega

def splitPow (i j : σ) {m : ℕ} (d : Fin (m*m)) : σ →₀ ℕ :=
  Finsupp.single i (d.val % m) + Finsupp.single j (d.val / m)

lemma split_degree (i j : σ) (d : Fin (side k * side k)) :
    (splitPow i j d).degree ≤ 2 * (k / 12) := by
  have hp : 0 < side k := Nat.zero_lt_succ ..
  have hu := Nat.mod_lt d.val hp
  have hv := (Nat.div_lt_iff_lt_mul hp).mpr d.isLt
  rw [splitPow,map_add,Finsupp.degree_single,Finsupp.degree_single]
  unfold side at *
  omega

lemma emb_degree (e : Z ↪ σ) (d : Rest Z k) :
    (Finsupp.embDomain e d.val).degree ≤ k / 2 := by
  rw [Finsupp.embDomain_eq_mapDomain,Finsupp.degree_mapDomain]
  exact d.le

def double (k : ℕ) (i j : σ) (hij : i ≠ j) (e : Z ↪ σ)
    (hi : i ∉ Set.range e) (hj : j ∉ Set.range e) :
    Scheme σ (Rest Z k) (side k * side k) k where
  pow := splitPow i j
  rem := fun u => Finsupp.embDomain e u.val
  index := fun d => d i + side k * d j
  tail := fun d u => ∀ z, d (e z) = u.val z
  small := by
    intro a b c u
    simp only [map_add]
    have ha := split_degree i j a
    have hb := split_degree i j b
    have hc := split_degree i j c
    have hu := emb_degree e u
    omega
  count := by
    intro a b c u
    simp only [splitPow,Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm,
      Finsupp.embDomain_of_notMem_range _ _ _ hi,Finsupp.embDomain_of_notMem_range _ _ _ hj]
    simp only [Nat.mul_add]
    have h₁ := Nat.mod_add_div a.val (side k)
    have h₂ := Nat.mod_add_div b.val (side k)
    have h₃ := Nat.mod_add_div c.val (side k)
    omega
  exact := by
    intro a b c u v
    have h₁ (z : Z) : e z ≠ i := fun he => hi ⟨z,he⟩
    have h₂ (z : Z) : e z ≠ j := fun he => hj ⟨z,he⟩
    simp only [splitPow,Finsupp.add_apply,Finsupp.single_eq_of_ne (h₁ _),
      Finsupp.single_eq_of_ne (h₂ _),Finsupp.embDomain_apply_self,zero_add]
    exact ⟨fun h => (Mon.ext (Finsupp.ext h)).symm, by rintro rfl; simp⟩

def single (k : ℕ) (i : σ) (e : Z ↪ σ) (hi : i ∉ Set.range e) :
    Scheme σ (Rest Z k) (singleSide k) k where
  pow := fun d => Finsupp.single i d.val
  rem := fun u => Finsupp.embDomain e u.val
  index := fun d => d i
  tail := fun d u => ∀ z, d (e z) = u.val z
  small := by
    intro a b c u
    simp only [map_add,Finsupp.degree_single]
    have hu := emb_degree e u
    unfold singleSide at *
    omega
  count := by
    intro a b c u
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.embDomain_of_notMem_range _ _ _ hi,add_zero]
  exact := by
    intro a b c u v
    have h₁ (z : Z) : e z ≠ i := fun he => hi ⟨z,he⟩
    simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne (h₁ _),
      Finsupp.embDomain_apply_self,zero_add]
    exact ⟨fun h => (Mon.ext (Finsupp.ext h)).symm, by rintro rfl; simp⟩

theorem Scheme.last_le {q : ℕ} (s : Scheme σ Z q k) (i : Fin q × Z) :
    (s.last i).degree ≤ k := by
  have h := s.small i.1 i.1 i.1 i.2
  rw [map_add] at h
  exact (Nat.le_add_left ..).trans h

variable [Field K]

theorem double_tags {x : N → σ → K} {d f : Finset K}
    (i j : σ) (hij : i ≠ j) (e : Z ↪ σ)
    (hi : i ∉ Set.range e) (hj : j ∉ Set.range e)
    (hd : ∀ n, x n i ∈ d) (hf : ∀ n, x n j ∈ f)
    (hinj : Function.Injective (fun n => (x n i,x n j)))
    (ha : d.card * (k+1) ≤ a) (hb : f.card * (k+1) ≤ b) :
    Select k x (fun _ => grid (a := a) (b := b) (X i) (X j))
      (double k i j hij e hi hj).first :=
  select_grid i j hd hf hinj ha hb
    (fun t : Fin (side k * side k) => t.val % side k)
    (fun t => t.val / side k)

theorem single_tags {x : N → σ → K} {d : Finset K}
    (i : σ) (e : Z ↪ σ) (hi : i ∉ Set.range e)
    (hd : ∀ n, x n i ∈ d)
    (hinj : Function.Injective (fun n => x n i))
    (ha : d.card * (k+1) ≤ a) :
    Select k x (fun _ (z : Fin a) => X i ^ z.val) (single k i e hi).first :=
  select_axis i hd hinj ha Fin.val

theorem build_reader {V R U : Type} {q : ℕ} [Fintype V] [Fintype R] [Finite σ]
    [CharZero K] {x : N → σ → K} (s : Scheme σ U q k)
    {w : V → MvPolynomial σ K} {r : N → R → MvPolynomial σ K}
    (hw : Select k x (fun _ => w) s.first)
    (hr : StackBound.HasLeftInv (ordinary k x r)) :
    ∃ S : Reader N (Fin q) U (Mon σ k) V R K, S.good (jetProbe k x w r) :=
  s.reader_exists (c := fun i => (i.val : K))
    (fun _ _ h => Fin.ext (Nat.cast_injective (R := K) h)) hw
    (select_rows hr s.last s.last_le)

end Consecutive.Label
end
end
end FileLabelScheme

-- Runs.LabelPadding
section FileLabelPadding
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K N V R O O' J U σ : Type} [Field K]

def Reader.lift [Fintype O] (g : O → O') (S : Reader N J U O V R K) :
    Reader N J U O' V R K where
  evalL := S.evalL
  evalP := S.evalP
  evalT := S.evalT
  evalM := fun n j u o' => ∑ o, if g o = o' then S.evalM n j u o else 0

lemma Reader.good.lift [Fintype O] [Fintype V] [Fintype R] [Fintype O']
    {S : Reader N J U O V R K} {z : Probe N O V R K} {z' : Probe N O' V R K}
    (hs : S.good z) (g : O → O') (hh : ∀ n o v w r, z' n (g o) v w r = z n o v w r) :
    (S.lift g).good z' := by
  intro n j u i h k u'
  rw [← hs n j u i h k u']
  unfold Reader.lift
  simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  conv_lhs =>
    arg 2; ext o; arg 2; ext v; arg 2; ext w
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext o; arg 2; ext v
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext o
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_eq_single (g o)]
  · simp [hh]
  · intro o' _ ho'
    simp [Ne.symm ho']
  · simp

lemma Supply.spans.pull [Fintype J] [Fintype U]
    {w : Supply J U V R K} {z : Probe N O V R K} {z' : Probe N O' V R K}
    (hw : w.spans z)
    (hh : ∀ n o', (∀ v p r, z' n o' v p r = 0) ∨
      ∃ o, ∀ v p r, z' n o' v p r = z n o v p r) :
    w.spans z' := by
  intro n o'
  rcases hh n o' with h|⟨o,h⟩
  · exact ⟨0, by simp [h,Supply.eval]⟩
  · obtain ⟨c,hc⟩ := hw n o
    exact ⟨c, fun v p r => (h v p r).trans (hc v p r)⟩

def pad (k : ℕ) {k' : ℕ} (z : Probe N (Mon σ k') V R K) : Probe N (Mon σ k') V R K :=
  fun n o v w r => if o.val.degree ≤ k then z n o v w r else 0

variable {k k' : ℕ} {x : N → σ → K} {w : V → MvPolynomial σ K}
  {r : N → R → MvPolynomial σ K}

lemma padded_reader [Finite σ] [Fintype V] [Fintype R]
    {S : Reader N J U (Mon σ k) V R K} (hs : S.good (jetProbe k x w r))
    (h : k ≤ k') : ∃ T : Reader N J U (Mon σ k') V R K,
      T.good (pad k (jetProbe k' x w r)) := by
  let g : Mon σ k → Mon σ k' := fun o => ⟨o.val,o.le.trans h⟩
  exact ⟨S.lift g,hs.lift g (fun n o v v' i => by simp [pad, g, o.le, jetProbe])⟩

lemma padded_span [Fintype J] [Fintype U] {W : Supply J U V R K}
    (hs : W.spans (jetProbe k x w r)) : W.spans (pad k (jetProbe k' x w r)) := by
  apply hs.pull
  intro n o
  by_cases he : o.val.degree ≤ k
  · exact Or.inr ⟨⟨o.val,he⟩,by simp [pad,jetProbe,he]⟩
  · exact Or.inl (by simp [pad,he])

end Consecutive.Label
end
end
end FileLabelPadding

-- Runs.LabelPrices
section FileLabelPrices
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price

variable {A D B I N O V R K J U C F : Type} [Field K]

abbrev level (p : Placement) (A D B J U : Type) :=
  p.ref (log (Nat.card A)) (log (Nat.card D))
    (log (Nat.card B) + log (Nat.card U)) (log (Nat.card J)) 0

lemma level_eq (p : Placement) (A D B J U : Type) :
    level p A D B J U = reference p.A p.L p.M p.P p.T A D B J U := by
  unfold level Placement.ref reference StackBound.fee Placement.evals
  ring

def charge (p : Placement) (c f : ℝ) :=
  Flat.width p.evals * c + dist p.M p.T * f

def fee (g : Stage) (c f : ℝ) :=
  max 0 (max (charge g.base c f) (charge g.second c f))

lemma fee_nonneg (g : Stage) (c f : ℝ) : 0 ≤ fee g c f := le_max_left ..

lemma level_mono (H : ColdPrice K) (p : Placement) (A D B : Type)
    {c f : ℝ} (hc : log (Nat.card C) ≤ log (Nat.card J) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card U) + f) :
    level p A D B C F ≤ level p A D B J U + charge p c f := by
  have h₁ := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ Flat.width p.evals from H.width_nonneg _ (by simp [Placement.evals]))
  have h₂ := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ dist p.M p.T from dist_nonneg)
  unfold level Placement.ref charge
  linarith only [h₁,h₂]

def Five [DecidableEq I] [Finite I] [Finite N] [Finite D] [Finite O] [Finite A]
    [Finite V] [Finite B] [Finite R] (H : ColdPrice K) (g : Stage)
    (Y : I → Col N D O × Leg A D V B R → K)
    (Z : Col N D O × Leg A D V B R → K) (J U : Type) (χ ε : ℝ) : Prop :=
  (∀ i,
    (↑(level g.base A D B J U - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I (Col N D O) A D V B R) (stack Y {i} 0)) ∧
  (∀ S, S.Nonempty → H.val (g.base.raw I (Col N D O) A D V B R) (stack Y S 0) ≤
      ↑(level g.base A D B J U + ε)) ∧
  ((↑(level g.base A D B J U - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I (Col N D O) A D V B R) (spike I Z)) ∧
  (∀ S, S.Nonempty → H.val (g.second.raw I (Col N D O) A D V B R) (stack Y S 0) ≤
      ↑(level g.second A D B J U + ε)) ∧
  H.val (g.second.raw I (Col N D O) A D V B R) (spike I Z) ≤
    ↑(level g.second A D B J U + ε)

variable [Fintype C] [Nonempty C] [Fintype F] [Nonempty F]
  [Finite A] [Nonempty A] [Fintype D] [Nonempty D] [Finite B] [Nonempty B]
  [Finite I] [DecidableEq I] [Fintype N]
  [Fintype O] [Fintype V] [Fintype R]

lemma upper_helpers (H : ColdPrice K) (p : Placement)
    (W : Supply C F V R K) (mask : D → A) (out : D → B)
    (e : I → N → Matrix D D K) (z : I → Probe N O V R K)
    (S : Finset I) (hz : ∀ i, W.spans (z i)) :
    H.val (p.raw I (Col N D O) A D V B R)
        (stack (fun i => group mask out (e i) (z i)) S 0) ≤
      ↑(level p A D B C F) := by
  rw [level_eq]
  have hzero : group mask out (0 : N → Matrix D D K) (0 : Probe N O V R K) = 0 := by
    funext ⟨⟨_,_,_⟩,⟨_,_,_,_,_⟩,_⟩
    simp [group]
  have up := upper_stack H.toPrice p.A p.L p.M p.P p.T W mask out e z 0 0 S
    (fun i _ => hz i) W.zero
  rw [hzero] at up
  exact up

lemma upper_target (H : ColdPrice K) (p : Placement)
    (W : Supply C F V R K) (mask : D → A) (out : D → B)
    (e₀ : N → Matrix D D K) (z₀ : Probe N O V R K)
    (hz₀ : W.spans z₀) :
    H.val (p.raw I (Col N D O) A D V B R)
      (spike I (group mask out e₀ z₀)) ≤ ↑(level p A D B C F) := by
  rw [level_eq]
  have up := upper_stack H.toPrice p.A p.L p.M p.P p.T W mask out
    (0 : I → N → Matrix D D K) 0 e₀ z₀ ∅ (by simp) hz₀
  have heq (Y : I → Col N D O × Leg A D V B R → K) (Z : Col N D O × Leg A D V B R → K) :
      stack Y ∅ Z = spike I Z := by
    funext x
    rcases x with ⟨_ | (_ | i), z⟩ <;> simp [stack,spike]
  rw [heq] at up
  exact up

variable [Nonempty N] [Fintype J] [Nonempty J] [Finite U] [Nonempty U]

theorem bounds (H : ColdPrice K) (g : Stage)
    (W W₀ : Supply C F V R K)
    (mask : D → A) (out : D → B)
    (e : I → N → Matrix D D K) (e₀ : N → Matrix D D K)
    (z : I → Probe N O V R K) (z₀ : Probe N O V R K)
    {χ c f : ℝ}
    (hG : 0 < g.G) (ht : g.t ^ 2 ≤ 1) (hχ : 0 ≤ χ)
    (hA : log (Nat.card A) ≤ χ) (hB : log (Nat.card B) ≤ g.G/2 * χ)
    (hc : log (Nat.card C) ≤ log (Nat.card (N × J)) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card U) + f)
    (hm : StackBound.Balanced mask) (ho : StackBound.Balanced out)
    (he : ∀ i n, StackBound.HasLeftInv (e i n))
    (he₀ : ∀ n, StackBound.HasLeftInv (e₀ n))
    (hz : ∀ i, W.spans (z i)) (hz₀ : W₀.spans z₀)
    (hs : ∀ i, ∃ S : Reader N J U O V R K, S.good (z i))
    (hs₀ : ∃ S : Reader N J U O V R K, S.good z₀) :
    Five H g (fun i => group mask out (e i) (z i)) (group mask out e₀ z₀)
        (N × J) U χ (fee g c f) := by
  have low : (↑(level g.base A D B (N × J) U - 7*g.gap*χ) : WithBot ℝ) ≤
      ↑(reference g.A g.L g.M g.P g.T A D B (N × J) U -
        2 * (StackBound.fee g.A g.L g.M g.T A D B -
             StackBound.fee g.A g.flat.L g.flat.M g.T A D B)) := by
    rw [level_eq, WithBot.coe_le_coe]
    exact sub_le_sub le_rfl (g.mirror_fee _ _ _ hG ht hχ hA hB)
  have up (p : Placement) (hp : charge p c f ≤ fee g c f) :
      (↑(level p A D B C F) : WithBot ℝ) ≤
      ↑(level p A D B (N × J) U + fee g c f) :=
    WithBot.coe_le_coe.mpr ((level_mono H p A D B hc hf).trans (add_le_add le_rfl hp))
  have hbase := up g.base ((le_max_left ..).trans (le_max_right ..))
  have hsecond := up g.second ((le_max_right ..).trans (le_max_right ..))
  refine ⟨?_,fun S _ => (upper_helpers H _ W mask out e z S hz).trans hbase,
    ?_,fun S _ => (upper_helpers H _ W mask out e z S hz).trans hsecond,
    (upper_target H _ W₀ mask out e₀ z₀ hz₀).trans hsecond⟩
  · intro i
    obtain ⟨S,hS⟩ := hs i
    refine low.trans (lower_selected H.toPrice g.eval_bonus g.mirror hS
      mask out (e i) hm ho (he i) _ (some (some i)) ?_)
    intro x
    simp [stack]
  · obtain ⟨S,hS⟩ := hs₀
    exact low.trans (lower_selected H.toPrice g.eval_bonus g.mirror hS
      mask out e₀ hm ho he₀ _ (some none) (fun _ => rfl))

end Consecutive.Label
end
end
end FileLabelPrices

-- Runs.LabelIntegral
section FileLabelIntegral
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Integral Consecutive.Rank
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {A D B I N O V R K J U C F S : Type} [Field K] [CommRing S] {n : ℕ}

theorem balanced [Fintype D] [Fintype A] [Nonempty D] {m : D → A}
    (h : Transport.EvenFibers m) :
    StackBound.Balanced (fun x : Channels n D => m ∘ x) := by
  obtain ⟨e,he⟩ := h.exists_prod
  exact ⟨Channels n (Fin (Fintype.card D / Fintype.card A)), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

theorem joint_left [Fintype D] [DecidableEq D]
    (φ : S →+* K) (hinj : Function.Injective φ) (M : Fin n → Matrix D D S)
    (hdet : ∀ j, (M j).det ≠ 0) :
    StackBound.HasLeftInv (piKronecker (fun j => (M j).map φ)) := by
  have hinv : IsUnit (piKronecker (fun j => (M j).map φ)) := by
    apply isUnit_piKronecker
    intro j
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (φ.mapMatrix (M j)).det ≠ 0
    rw [← RingHom.map_det, ← map_zero φ]
    exact hinj.ne (hdet j)
  obtain ⟨p,hp⟩ := IsUnit.exists_left_inv hinv
  refine ⟨p,?_⟩
  rw [hp]
  ext i j
  simp only [Matrix.one_apply]
  split <;> simp_all only

variable [Fintype C] [Nonempty C] [Fintype F] [Nonempty F]
  [Fintype A] [Nonempty A] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype B] [Nonempty B] [Finite I] [DecidableEq I] [Fintype N] [Nonempty N]
  [Fintype O] [Fintype V] [Fintype R]
  [Fintype J] [Nonempty J] [Finite U] [Nonempty U]

theorem integral_bounds (φ : S →+* K) (hinj : Function.Injective φ)
    (H : ColdPrice K) (g : Stage)
    (W W₀ : Supply C F V R K)
    (mask : D → A) (out : D → B)
    (M : I → N → Fin n → Matrix D D S) (M₀ : N → Fin n → Matrix D D S)
    (z : I → Probe N O V R S) (z₀ : Probe N O V R S)
    {χ c f : ℝ}
    (hG : 0 < g.G) (ht : g.t ^ 2 ≤ 1) (hχ : 0 ≤ χ)
    (hA : log (Nat.card (Channels n A)) ≤ χ)
    (hB : log (Nat.card (Channels n B)) ≤ g.G/2 * χ)
    (hc : log (Nat.card C) ≤ log (Nat.card (N × J)) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card U) + f)
    (hm : Transport.EvenFibers mask) (ho : Transport.EvenFibers out)
    (he : ∀ i u j, (M i u j).det ≠ 0)
    (he₀ : ∀ u j, (M₀ u j).det ≠ 0)
    (hz : ∀ i, W.spans (probeMap φ (z i))) (hz₀ : W₀.spans (probeMap φ z₀))
    (hs : ∀ i, ∃ L : Reader N J U O V R K, L.good (probeMap φ (z i)))
    (hs₀ : ∃ L : Reader N J U O V R K, L.good (probeMap φ z₀)) :
    Five H g (fun i => φ ∘ block mask out (M i) (z i))
        (φ ∘ block mask out M₀ z₀) (N × J) U χ (fee g c f) := by
  simp only [block_map]
  exact bounds H g W W₀ (fun x => mask ∘ x) (fun y => out ∘ y)
    (fun i u => piKronecker (fun j => (M i u j).map φ))
    (fun u => piKronecker (fun j => (M₀ u j).map φ))
    (fun i => probeMap φ (z i)) (probeMap φ z₀) hG ht hχ hA hB hc hf
    (balanced hm) (balanced ho)
    (fun i u => joint_left φ hinj _ (he i u)) (fun u => joint_left φ hinj _ (he₀ u))
    hz hz₀ hs hs₀

end Consecutive.Label
end
end
end FileLabelIntegral

-- Runs.LabelOrdinary
section FileLabelOrdinary
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Decode

variable {σ τ N K V R : Type} [Field K] [Fintype τ] [DecidableEq τ]
  {I : τ → Finset (σ →₀ ℕ)} {k : ℕ}

def weighted (I : τ → Finset (σ →₀ ℕ)) (h : τ → MvPolynomial σ K)
    (c : τ → K) (r : Row I) : MvPolynomial σ K :=
  (C (c r.1) * h r.1) * monomial r.2.val 1

def pick (a : τ) : τ → K := fun b => if b = a then 1 else 0

def matrixAt (k : ℕ) (x : σ → K) (r : R → MvPolynomial σ K) :
    Matrix R (Mon σ k) K := Matrix.of fun i j => coeff j.val (translate x (r i))

omit [Fintype τ] in
lemma pick_matrix (k : ℕ) (x : σ → K) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ K) (a : τ) :
    matrixAt k x (weighted I h (pick a)) = probe k I h x a := by
  ext r j
  by_cases he : r.1 = a <;> simp [weighted,matrixAt,pick,he,probe]

omit [Fintype τ] in
lemma diff_matrix (k : ℕ) (x : σ → K) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ K) (a b : τ) :
    matrixAt k x (weighted I h (pick a - pick b)) =
      probe k I h x a - probe k I h x b := by
  rw [←pick_matrix,←pick_matrix]
  ext r j
  simp [matrixAt, weighted, sub_mul]

lemma weighted_matrix (k : ℕ) (x : σ → K) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ K) (c : τ → K) :
    matrixAt k x (weighted I h c) = ∑ b, c b • probe k I h x b := by
  ext r j
  rw [Matrix.sum_apply, Finset.sum_eq_single r.1]
  · simp [matrixAt, weighted,probe,mul_assoc]
  · intro b _ hb; simp [probe,hb.symm]
  · simp

lemma weighted_full [DecidableEq σ] [DecidableEq N]
    {v : σ → ℝ} {x : N → σ → K} {b : ℝ}
    {h : τ → MvPolynomial σ K} {a : τ} {c : τ → K}
    (hx : Separated x v b) (hv : ∀ i, v i ≤ 1)
    (hcov : Covers (I a) v (selectorCost b k))
    (hn : ∀ l, eval (x l) (h a) ≠ 0) (hc : c a = 1) :
    StackBound.HasLeftInv (ordinary k x (fun _ => weighted I h c)) := by
  obtain ⟨Q,hQ⟩ := hx.probe_recover hv a hcov hn
  refine ⟨Q,?_⟩
  ext l ⟨n,o⟩
  change (Q * matrixAt k (x n) (weighted I h c)) l o = _
  rw [weighted_matrix,Matrix.mul_sum,Matrix.sum_apply,Finset.sum_eq_single a]
  · rw [hc,one_smul,hQ]
    simp [Matrix.one_apply]
  · intro b _ hb
    rw [Matrix.mul_smul,Matrix.smul_apply,hQ]
    simp [hb.symm]
  · simp

variable {R' : Type}

def change [Fintype R] (G : Matrix R' R K) (r : R → MvPolynomial σ K) :
    R' → MvPolynomial σ K := fun i => lin (G i) r

lemma change_matrix [Fintype R] (G : Matrix R' R K)
    (k : ℕ) (x : σ → K) (r : R → MvPolynomial σ K) :
    matrixAt k x (change G r) = G * matrixAt k x r := by
  ext i j
  simp only [change,matrixAt,lin,map_sum,map_mul,translate_C,Matrix.of_apply,
    Matrix.mul_apply,coeff_sum_apply,coeff_C_mul_apply]

lemma change_full [Fintype R] [Fintype R'] [DecidableEq R]
    {G : Matrix R' R K} {G' : Matrix R R' K} {r : N → R → MvPolynomial σ K}
    (hG : G' * G = 1) {x : N → σ → K} (hr : StackBound.HasLeftInv (ordinary k x r)) :
    StackBound.HasLeftInv (ordinary k x (fun n => change G (r n))) := by
  have he : ordinary k x (fun n => change G (r n)) = G * ordinary k x r := by
    ext i ⟨n,j⟩
    exact congrArg (fun A => A i j) (change_matrix G k (x n) (r n))
  obtain ⟨Q,hQ⟩ := hr
  refine ⟨Q*G',?_⟩
  rw [he, Matrix.mul_assoc, ← Matrix.mul_assoc G', hG, Matrix.one_mul,hQ]

lemma couple_matrix [Finite σ] (k : ℕ) (w : V → MvPolynomial σ K)
    (x : N → σ → K) (r : N → R → MvPolynomial σ K) :
    couple (Rank.tags k w x) (fun n => matrixAt k (x n) (r n)) = jetProbe k x w r :=
  Rank.couple_tags k w x r

lemma pad_matrix [Finite σ] (k j : ℕ) (w : V → MvPolynomial σ K)
    (x : N → σ → K) (r : N → R → MvPolynomial σ K) :
    couple (Rank.keepOrders (fun o => o.val.degree ≤ k) (Rank.tags j w x))
      (fun n => matrixAt j (x n) (r n)) = pad k (jetProbe j x w r) :=
  Rank.padded_tags k j w x r

end Consecutive.Label
end
end
end FileLabelOrdinary

-- Runs.LabelCoordinates
section FileLabelCoordinates
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Decode

variable {σ Z N K : Type} [Field K]

structure Pair (σ Z : Type) where
  i : σ
  j : σ
  e : Z ↪ σ
  ne : i ≠ j
  hi : i ∉ Set.range e
  hj : j ∉ Set.range e
  cover : ∀ a : σ, a = i ∨ a = j ∨ a ∈ Set.range e

structure Axis (σ Z : Type) where
  i : σ
  e : Z ↪ σ
  hi : i ∉ Set.range e
  cover : ∀ a : σ, a = i ∨ a ∈ Set.range e

variable [Fintype σ] [Fintype Z]

theorem axis_factor (p : Axis σ Z) (m : σ →₀ ℕ) :
    monomial m (1 : K) = X p.i ^ (m p.i) * ∏ z, X (p.e z) ^ (m (p.e z)) := by
  have hs : Finset.univ.image p.e = (Finset.univ : Finset σ).erase p.i := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨z,rfl⟩ h
      exact p.hi ⟨z,h⟩
    · intro h
      exact (p.cover a).resolve_left h
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.i), ← hs,
    Finset.prod_image p.e.injective.injOn]

theorem pair_factor (p : Pair σ Z) (m : σ →₀ ℕ) :
    monomial m (1 : K) = X p.i ^ (m p.i) * X p.j ^ (m p.j) *
        ∏ z, X (p.e z) ^ (m (p.e z)) := by
  have hs : Finset.univ.image p.e = ((Finset.univ : Finset σ).erase p.i).erase p.j := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨fun h => p.hj ⟨z,h⟩,fun h => p.hi ⟨z,h⟩⟩
    · intro h
      exact ((p.cover a).resolve_left h.2).resolve_left h.1
  have hj : p.j ∈ (Finset.univ : Finset σ).erase p.i :=
    Finset.mem_erase.mpr ⟨p.ne.symm,Finset.mem_univ _⟩
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.i),
    ← Finset.mul_prod_erase _ _ hj, ← hs,
    Finset.prod_image p.e.injective.injOn,mul_assoc]

variable {a b l m n : ℕ} {τ : Type} [Fintype τ] {I : τ → Finset (σ →₀ ℕ)}

def Pair.rows (p : Pair σ Z) (hm : 0 < m) (hn : 0 < n)
    (hx : ∀ r : Row I, r.2.val p.i < a*m)
    (hy : ∀ r : Row I, r.2.val p.j < b*n)
    (hz : ∀ r : Row I, ∀ z, r.2.val (p.e z) < l) :
    Fibres τ Z a b l → Row I → Box m n → K :=
  unitRows (fun r => rowIndex hm hn r.1 (r.2.val p.i) (r.2.val p.j) (hx r) (hy r)
    (fun z => ⟨_,hz r z⟩))

theorem Pair.rep (p : Pair σ Z) (hm : 0 < m) (hn : 0 < n)
    (hx : ∀ r : Row I, r.2.val p.i < a*m)
    (hy : ∀ r : Row I, r.2.val p.j < b*n)
    (hz : ∀ r : Row I, ∀ z, r.2.val (p.e z) < l)
    (h : N → τ → MvPolynomial σ K) (c : N → τ → K) :
    Represent (grid (X p.i) (X p.j)) (p.rows hm hn hx hy hz)
      (fun t => weighted I (h t) (c t)) := by
  have eq : (fun t => weighted I (h t) (c t)) =
    (fun t (r : Row I) => C (c t r.1) * h t r.1 *
      (X p.i ^ r.2.val p.i * X p.j ^ r.2.val p.j *
      ∏ z, X (p.e z) ^ r.2.val (p.e z))) := by
    funext t r
    rw [weighted, pair_factor p]
  rw [eq]
  exact row_repr hm hn (X p.i) (X p.j) (fun z => X (p.e z)) Sigma.fst
    (fun r : Row I => r.2.val p.i) (fun r => r.2.val p.j) hx hy
    (fun r z => ⟨_,hz r z⟩) (fun t s => C (c t s) * h t s)

def Axis.rows (p : Axis σ Z) (hm : 0 < m)
    (hx : ∀ r : Row I, r.2.val p.i < a*m)
    (hz : ∀ r : Row I, ∀ z, r.2.val (p.e z) < l) :
    Fibres τ Z a 1 l → Row I → Fin m → K :=
  unitRows (fun r => ((r.1,⟨_,(Nat.div_lt_iff_lt_mul hm).mpr (hx r)⟩,0,
    fun z => ⟨_,hz r z⟩),⟨_,Nat.mod_lt (r.2.val p.i) hm⟩))

theorem Axis.rep (p : Axis σ Z) (hm : 0 < m)
    (hx : ∀ r : Row I, r.2.val p.i < a*m)
    (hz : ∀ r : Row I, ∀ z, r.2.val (p.e z) < l)
    (h : N → τ → MvPolynomial σ K) (c : N → τ → K) :
    Represent (fun v => X p.i ^ v.val) (p.rows hm hx hz)
      (fun t => weighted I (h t) (c t)) := by
  apply unit_repr
  intro t
  refine ⟨fun (s,i',_,u) => C (c t s) * h t s *
    (X p.i ^ (m*i'.val) * ∏ z, X (p.e z) ^ (u z).val), ?_⟩
  intro r
  rw [weighted,axis_factor p]
  dsimp
  have he : (X p.i : MvPolynomial σ K) ^ (m*(r.2.val p.i/m)) *
      X p.i ^ (r.2.val p.i % m) = X p.i ^ r.2.val p.i := by
    rw [← pow_add,Nat.div_add_mod]
  conv_lhs => rw [← he]
  ring

end Consecutive.Label
end
end
end FileLabelCoordinates
