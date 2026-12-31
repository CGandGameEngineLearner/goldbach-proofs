import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part023
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P124
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part024
-- SPDX-License-Identifier: Apache-2.0

-- Lens
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Lens.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2.Jets (LocalizesV)
/- The explicit transfer over the scalar model also adapts the Apache-2.0 proof
in CGandGameEngineLearner/goldbach-proofs, HilbertRationalRankAlgorithm.P124.
That file credits openai/math, the goldbach-proofs contributors and
cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

open OAI.NumberTheory OAI.NumberTheory.RankCircuits EC NSA Pas NumberField

namespace OAI.NumberTheory.RFS

variable {u : ParamV}

namespace ActDataVBc

variable (D : ActDataVBc u)

abbrev View := InfinitePlace D.K

instance avBc025Line36 : IsTotallyComplex D.K where
  isComplex v := by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro h
    obtain ⟨i,hi⟩ := D.arena.imag
    replace hi := congrArg (InfinitePlace.embedding_of_isReal h) hi
    rw [map_pow, map_neg, map_one] at hi
    exact (sq_nonneg _ |>.trans_eq hi).not_gt (by norm_num)

instance avBc025Line45 : IsTotallyComplex D.script.K :=
  inferInstanceAs (IsTotallyComplex D.K)

def lens (v : D.View) : Xtor u.dim ≃+ Xtor u.dim := D.arena.lens v.embedding

end ActDataVBc

namespace Jets

open Classical

variable {K : Amb} [NumberField K] [IsGalois ℚ K] {B : ArenaV u K}
  {A : Type} [Fintype A] {d : ℕ} {point : A → u.GridBc d} {t : Xtor u.dim}
  {ε τ R : ℝ} {M : Matrix A A K}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2400000 in
lemma weakenLocalVBc (h : LocalizesV B point t ε τ R M) {τ' R' : ℝ}
    (hτ : τ' ≤ τ) (hR : R ≤ R') : LocalizesV B point t ε τ' R' M := by
  intro e
  obtain ⟨s,r,hs,h₁,h₂,F,hr,hb⟩ := h e
  refine ⟨s,r,hs,fun g => (h₁ g).trans hR, fun g => (h₂ g).trans hR,
    F,hr,fun x y => (hb x y).trans ?_⟩
  gcongr

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2400000 in
lemma inflateLocalVBc {S : Type} [Fintype S] [Nonempty S]
    (h : LocalizesV B point t ε τ R M) (p : Port S A) :
    LocalizesV B (point ∘ p.get) t ε τ R (p.infM M) := by
  intro e
  obtain ⟨s,r,hs,hs₁,hs₂,F,hr,hb⟩ := h e
  refine ⟨s,r,hs,hs₁,hs₂,p.infM F,?_,fun x y => ?_⟩
  · have : Nonempty A := (inferInstance : Nonempty S).map p.get
    apply le_of_mul_le_mul_right _ (show 0 < (Nat.card A : ℝ) by exact_mod_cast Nat.card_pos)
    rw [← Nat.cast_mul, p.rank_infM, Nat.cast_mul, mul_right_comm ε,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    gcongr
  · by_cases hc : p.Fiber x y
    · simpa [Port.infM,Port.vary,hc] using hb (p.get x) (p.get y)
    · simp [Port.infM,Port.vary,hc,Real.exp_nonneg]

end Jets

namespace Arch.FrameVBc
open Jets Paint

variable {D : ActDataVBc u} {d : ℕ}

def Nearby (D : ActDataVBc u) (s : D.View → u.GridBc d → u.GridBc u.D) (t : Xtor u.dim) (R : ℝ) : Prop :=
  ∀ v (g : u.GridBc d), dist (D.lens v ((g : Xtor u.dim)+t)) (s v g : Xtor u.dim) ≤ R

def Localized (F : FrameVBc D d) (t : Xtor u.dim) (w ε R : ℝ) : Prop :=
  ∃ src dst : D.View → u.GridBc d → u.GridBc u.D,
    Nearby D src 0 R ∧ Nearby D dst t R ∧
    Sharp (D := D.script) (ι := u.GridBc d) F.point (fun v i j => dst v i = src v j) (wet D.script F.raw) w ε

def localMatrixV {S:Obj.{0}} [HIdx S] {K:Amb}
   (p:(Arr S (fixed (u.GridBc d)))) (t:Xtor u.dim) (w ε R:ℝ) (M:HMatrix S S K) (n:(fixed ℕ))
   [NumberField K] [IsGalois ℚ K] (B:ArenaV u K):Prop :=
 (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) p) M) n) ?_;exact (λρ =>
   letI:Fintype ρ.1.1.1.1.2:=ρ.1.1.1.2
   LocalizesV B ρ.1.1.2 t ε ((ρ.2:ℕ)*(10*w)) R ρ.1.2))
private abbrev MapPair (d : ℕ) (u : ParamV):=(u.GridBc d->u.GridBc u.D)×(u.GridBc d->u.GridBc u.D)
open Classical in
private def covered {S:Type} [Fintype S] (b:S->u.GridBc d) (Z:Matrix S S ℂ)
 (t:Xtor u.dim) (w ε R:ℝ) (k:ℕ) (l:Xtor u.dim ≃+ Xtor u.dim) (a:MapPair d u) (Y:Matrix S S ℂ) :=
 (∀ g:u.GridBc d,dist (l g) (a.1 g:Xtor u.dim)<=R) ∧
 (∀ g:u.GridBc d,dist (l (g.val+t)) (a.2 g:Xtor u.dim)<=R) ∧
 (Y.rank:ℝ)<=ε*Fintype.card S ∧
 ∀ x y, ‖(if a.2 (b x)=a.1 (b y) then 0 else Z x y) - Y x y‖ <= Real.exp (-(k*(10*w)))
open Classical in
private def capture {S:Obj.{0}} [HIdx S]
   (p:(Arr S (fixed (u.GridBc d)))) (m:HMatrix S S ℂ) (t:Xtor u.dim) (w ε R:ℝ)
   (n:(fixed ℕ)) (l:Xtor u.dim ≃+ Xtor u.dim) (s:Hy (MapPair d u)) (F:HMatrix S S ℂ):Prop :=
 (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) p) m) n) s) F) ?_;exact (λρ =>
   letI:Fintype ρ.1.1.1.1.1.1.2:=ρ.1.1.1.1.1.2
   covered ρ.1.1.1.1.2 ρ.1.1.1.2 t w ε R ρ.1.1.2 l ρ.1.2 ρ.2))
private lemma transferSliceV {U:Type} [Fintype U] (v:D.View) (n:ℕ)
  (p:U->u.GridBc d) (B:Matrix U U (MonoidAlgebra D.K Gate)) (t:Xtor u.dim) (w ε R:ℝ)
  (h:LocalizesV D.arena p t ε ((n:ℝ)*(10*w)) R (B.map λa=>a.coeff 1)):
  ∃ s:MapPair d u, ∃ A:Matrix U U ℂ,
   covered p ((B.map λa=>a.coeff 1).map v.embedding) t w ε R n (D.lens v) s A:=by
 obtain ⟨s,r,-,s₁,r₁,F,hF,g⟩:=h (v.embedding)
 exact⟨(s,r),F,s₁,r₁,hF,g⟩
private abbrev carrierV{Γ:Type*} (_:Context Γ):=Γ
variable{w ε R:ℝ}
set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma chooseMapV [NeZero d] {F:FrameVBc D d} {t:Xtor u.dim} (v:D.View)
   (h:localMatrixV F.point t w ε R F.raw.matrix D.n D.arena):
   ∃ (s:Hy (MapPair d u)), ∃ A:HMatrix D.S D.S ℂ,
       capture F.point (wet D.script F.raw v) t w ε R D.n (D.lens v) s A:=by
 classical
 unfold wet
 revert h
 let C:=adB1 (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) D.n) F.point) F.raw
 refine Claim.use (C:=C) ?_ ?_
 · constructor
   apply impV
   · apply propV
     apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · apply pushV
             · exact emptyV
             · exact (prev (prev (prev (prev here))))
           · exact (prev (prev (prev here)))
         · exact (prev here)
       · apply dataD
         · apply pushV
           · apply pushV
             · exact emptyV
             · exact (prev (prev (prev (prev here))))
           · exact here
         all_goals rfl
     · exact (prev (prev here))
   · refine someV (C:=C) (a:=λ _:carrierV C=>MapPair d u) (q:=λr=>
       letI:Fintype r.1.1.1.1.1.2:=r.1.1.1.1.2
       ∃ A:Matrix r.1.1.1.1.1.2 r.1.1.1.1.1.2 ℂ,
         covered r.1.1.2 ((r.1.2.map λa=>a.coeff 1).map v.embedding)
           t w ε R r.1.1.1.2 (D.lens v) r.2 A) constV ?_
     intro s
     apply laterV
     · apply someV
       case h =>
         apply typeV
         apply pushV
         · apply pushV
           · exact emptyV
           · exact (prev (prev (prev (prev (prev here)))))
         · exact (prev (prev (prev (prev (prev here)))))
       case k =>
         intro A
         apply propV
         apply pushV
         · apply pushV
           · apply pushV
             · apply pushV
               · apply pushV
                 · apply pushV
                   · apply pushV
                     · exact emptyV
                     · exact (prev (prev (prev (prev (prev (prev here))))))
                   · exact (prev (prev (prev (prev (prev here)))))
                 · exact (prev (prev (prev here)))
               · apply dataD
                 apply pushV
                 · apply pushV
                   · exact emptyV
                   · exact (prev (prev (prev (prev (prev (prev here))))))
                 · exact (prev (prev here))
                 all_goals rfl
             · exact (prev (prev (prev (prev here))))
           · exact (prev here)
         · exact here
     · rfl
 rintro ⟨⟨⟨⟨⟨_,U⟩,fin⟩,n⟩,p⟩,B⟩ h
 let _ := fin
 have h':=transferSliceV (D:=D) (U:=U) v n p B t w ε R h
 exact h'
open Classical in
private lemma passBoundV {S:Type} [Fintype S] (b:S->u.GridBc d) (Z:Matrix S S ℂ)
   (t:Xtor u.dim) (w ε R:ℝ) (n:ℕ) (l:Xtor u.dim ≃+ Xtor u.dim) (s:MapPair d u) (A:Matrix S S ℂ)
   (h:covered b Z t w ε R n l s A):
   ∀ i j, ‖((Matrix.of λx y => @ite ℂ (s.2 (b x)=s.1 (b y)) (Classical.propDecidable _) 0 (Z x y)) - A) i j‖ ≤
    Real.exp ((n:ℝ) * -(10*w)):=by
 intro i j
 simp only [mul_neg,Matrix.sub_apply,Matrix.of_apply]
 have e:=h.2.2.2 i j
 by_cases he:s.2 (b i)=s.1 (b j)
 · simp only [ite_eq_left he] at e ⊢
   exact e
 · simp only [ite_eq_right he] at e ⊢
   exact e
private lemma passRankV {S:Type} [Fintype S] (A:Matrix S S ℂ) (ε:ℝ)
  (h:(A.rank:ℝ)<=ε*Fintype.card S):(A.rank:ℝ)<=ε*Nat.card S:=by
 rw [Nat.card_eq_fintype_card]
 exact h
private lemma passCaptureV {S:Obj.{0}} [HIdx S] (p:Arr S (fixed (u.GridBc d)))
  (M:HMatrix S S ℂ) (n:fixed ℕ) (l:Xtor u.dim ≃+ Xtor u.dim) (s:MapPair d u) (A:HMatrix S S ℂ)
  (t:Xtor u.dim) (w ε R:ℝ) (h:capture p M t w ε R n l (std s) A):
  (∀ g:u.GridBc d,dist (l g) (s.1 g:Xtor u.dim)<=R) ∧
  (∀ g:u.GridBc d,dist (l (g.val+t)) (s.2 g:Xtor u.dim)<=R) ∧
  (rk A:(fixed ℝ)) <= std ε*hcard S ∧
  Lip (blocked p (λi j=>s.2 i=s.1 j) M - A) (n*std (-(10*w))):=by
 classical
 let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) n) p) M) A
 have hnear:(∀ g:u.GridBc d,dist (l g) (s.1 g:Xtor u.dim)<=R) ∧
   (∀ g:u.GridBc d,dist (l (g.val+t)) (s.2 g:Xtor u.dim)<=R):=by
  by_contra hn
  rw [wP False]
  revert h
  refine (askSt C _).use ?_
  exact λ _ v=>hn ⟨v.1,v.2.1⟩
 refine ⟨hnear.1,hnear.2,?_⟩
 revert h
 refine (askSt C _).use ?_
 intro x hx
 let _ : Fintype x.1.1.1.1.1.2:=x.1.1.1.1.2
 exact⟨passRankV x.2 ε hx.2.2.1,passBoundV x.1.1.2 x.1.2 t w ε R x.1.1.1.2 l s x.2 hx⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
lemma matrix_localizedV [NeZero d] {F:FrameVBc D d} {t:Xtor u.dim} (hw:0<=w)
  (h:localMatrixV F.point t w ε R F.raw.matrix D.n D.arena):
  Localized F t w ε R:=by
 classical
 have aux (v:D.View):
   ∃ (s:MapPair d u), ∃ A,
    (∀ g:u.GridBc d,dist (D.lens v g) (s.1 g:Xtor u.dim)<=R) ∧
    (∀ g:u.GridBc d,dist (D.lens v (g.val+t)) (s.2 g:Xtor u.dim)<=R) ∧
    (rk A:(fixed ℝ)) <= std ε*hcard D.S ∧
    Lip (blocked F.point (λi j=>s.2 i=s.1 j) (wet D.script F.raw v) - A)
     (D.n*std (- (10*w))):=by
  obtain ⟨s,A,hs⟩:=chooseMapV v h
  obtain ⟨s,rfl⟩:=MW.StdFinite.surj s
  exact ⟨s,A,passCaptureV F.point (wet D.script F.raw v) D.n (D.lens v) s A t w ε R hs⟩
 choose s A hs hr ht he using aux
 refine ⟨λv=>(s v).1,λv=>(s v).2,λv g=>by simpa using hs v g,hr,A,ht,?_⟩
 exact Rate.mono (c := -(10*w)) (λv=>⟨_,he v,Paint.st_std D.script _⟩) (by linarith)
variable [NeZero d] {j k : (fixed ℕ)} (J : ArchKitVBc D.arena)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma localized_tor {a : ℝ} (h : LocFitsVBc u w d a R)
    (p : HP D.S (HCoordVBc u d j)) (hd : d ∣ u.D) (hj : Sized D.n j a) (t : u.ΓBc) :
    Localized (tor J p t) (D.arena.iso t) w (torFluxVBc u) R := by
  apply matrix_localizedV h.2.1
  unfold tor
  simp only [ArchKitVBc.torOp, Op.inflate_ofMatrix, Op.matrix_ofMatrix]
  have hl := hj.lower
  have hp := hj.dyadic_atTopBc (J.tor_good d hd h.1)
  have ne := (inferInstance : Nonempty D.S)
  (revert hl hp ne; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) D.n) j) p) _).use ?_; rintro ⟨⟨⟨⟨⟨_,U⟩,sizeI⟩,n⟩,j⟩,p⟩ hl hp ne; let _ := sizeI)
  refine inflateLocalVBc (weakenLocalVBc (hp t).loc ?_ h.2.2.1) p
  have hL := u.L_posBc
  apply le_trans (mul_le_mul_of_nonneg_left h.2.2.2 (by positivity))
  rw [← mul_assoc]
  gcongr

end Arch.FrameVBc
end OAI.NumberTheory.RFS
end
end
