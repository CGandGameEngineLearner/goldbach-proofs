import Mathlib
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Collision

/- Vary a projection coefficient while keeping a source point fixed.
Subtracting the two first order identities detects the vertical derivative.
The denominator comparison uses ChartRanks by carl-joseph-lee. -/

noncomputable section
open MvPolynomial ChartRanks TrivSqZeroExt NodalCollision
open Conjectures.CenterManuscripts.ModelProjectionEquation

namespace NodalJet

variable {L : Type} [Field L] [CharZero L]

def liftD (δ : Derivation ℚ L L) : L →+* DualNumber L where
  toFun a := (a, δ a)
  map_zero' := TrivSqZeroExt.ext rfl (map_zero δ)
  map_one' := TrivSqZeroExt.ext rfl δ.map_one_eq_zero
  map_add' _ _ := TrivSqZeroExt.ext rfl (map_add δ _ _)
  map_mul' a b := by
    refine TrivSqZeroExt.ext rfl ?_
    change δ (a*b) = a*δ b + δ a*b
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]

omit [CharZero L] in
lemma snd_prod (x y : DualNumber L) :
    (x*y).snd = x.fst*y.snd + x.snd*y.fst := rfl

def atZ (δ : Derivation ℚ L L) (a b s : L) : ChartRanks.Poly L →+* DualNumber L :=
  eval₂Hom (liftD δ) ![(a,0),(b,s)]

lemma evaluate (δ : Derivation ℚ L L) (a b s t : L) (p : ChartRanks.Poly L) :
    (atZ δ a b s p).fst = aeval ![a,b] p ∧
    (atZ δ a b s p).snd - (atZ δ a b t p).snd =
      (s-t) * aeval ![a,b] (pderiv 1 p) := by
  have fstE (s : L) (q : ChartRanks.Poly L) : (atZ δ a b s q).fst = aeval ![a,b] q := by
    induction q using MvPolynomial.induction_on with
    | C c => rw [atZ,eval₂Hom_C,aeval_C]; rfl
    | add p q hp hq => rw [map_add,map_add,fst_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,fst_mul,hp,aeval_X,atZ,eval₂Hom_X']
      fin_cases i <;> rfl
  refine ⟨fstE s p,?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => rw [atZ,atZ,eval₂Hom_C,eval₂Hom_C,sub_self,pderiv_C,map_zero,mul_zero]
  | add p q hp hq =>
    simp only [map_add,snd_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,snd_prod,snd_prod,fstE,fstE,fstE,fstE,pderiv_mul,map_add,
      map_mul,map_mul,aeval_X]
    have Xs (r : L) : (atZ δ a b r (X i)).snd = ![(0:L),r] i := by
      rw [atZ,eval₂Hom_X']
      fin_cases i <;> rfl
    rw [Xs,Xs]
    rw [aeval_eq_eval] at hp
    fin_cases i
    · simp
      linear_combination a * hp
    · simp
      linear_combination b * hp

variable (cd : CurveData)
local instance primeL (c : CurveData) :
    (Ideal.span {fE c.L c.l}).IsPrime := planeCoord_isPrime c.fL_irred
local instance primeF (c : CurveData) :
    (Ideal.span {fE c.F c.l}).IsPrime := planeCoord_isPrime c.fF_irred

lemma represent {k : ℕ} {h : Y cd → cd.L} (hh : h ∈ S cd ^ k) :
    ∃ H ∈ cd.W cd.L cd.fL_irred k, Agrees cd H h := by
  rw [space] at hh
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨j,rfl⟩
    refine ⟨∏ i : Fin k, cd.sig cd.L cd.fL_irred (j i),
      Submodule.subset_span ⟨j,rfl⟩,?_⟩
    have H := Match.eval (sections cd) (∏ i : Fin k, X (j i) : MvPolynomial (Fin cd.n) cd.L)
    simpa only [map_prod,aeval_X] using H
  · exact ⟨0,Submodule.zero_mem _,0,0,by simp⟩
  · rintro x y _ _ ⟨X,hX,mX⟩ ⟨Y,hY,mY⟩
    exact ⟨X+Y,Submodule.add_mem _ hX hY,mX.add mY⟩
  · rintro a x _ ⟨X,hX,mX⟩
    refine ⟨a • X,Submodule.smul_mem _ a hX,?_⟩
    rw [Algebra.smul_def, Algebra.smul_def]
    exact (Match.const a).mul mX

lemma finish {k : ℕ} {H : PF cd} {h : Y cd → cd.L} (hh : Agrees cd H h)
    {p : ChartRanks.Poly cd.L} (hd : p.totalDegree ≤ k)
    (he : aeval ![cd.genYL,cd.genZL] p = H) : h ∈ P cd k := by
  have hm : Agrees cd H (aeval (xy cd) p) := by
    rw [← he]
    apply Match.eval
    intro i
    fin_cases i
    · exact pair_match cd 0
    · exact pair_match cd 1
  have hx := hh.add ((Match.const (-1)).mul hm)
  have e := hx.zero (same_kernel cd) (gen_inj cd) (pts_inj cd)
  simp only [map_neg,map_one,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at e
  exact ⟨⟨p,(mem_restrictTotalDegree _ _ _).mpr hd⟩,(e.mp trivial).symm⟩

lemma agree_unique {B : Type} [CommRing B] [Algebra cd.L B]
    (g : ChartRanks.Poly cd.L →ₐ[cd.L] B)
    (gl : g (fE cd.L cd.l) = 0) (gd : IsUnit (g (fE cd.L cd.D)))
    {x : PF cd} {y z : B}
    (my : Match (generic cd) g (fE cd.L cd.D) x y)
    (mz : Match (generic cd) g (fE cd.L cd.D) x z) : y = z := by
  have m := my.add ((Match.const (-1)).mul mz)
  simp only [map_neg,map_one,neg_one_mul,← sub_eq_add_neg,sub_self] at m
  obtain ⟨j,p,hp,hy⟩ := m
  rw [zero_mul] at hp
  have dv : fE cd.L cd.l ∣ p := (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mp hp.symm
  obtain ⟨q,rfl⟩ := dv
  rw [map_mul,gl,zero_mul] at hy
  exact sub_eq_zero.mp ((gd.pow j).mul_left_inj.mp (by rwa [zero_mul]))

lemma substitute {B : Type} [CommRing B] [Algebra cd.L B]
    (g : ChartRanks.Poly cd.L →ₐ[cd.L] B)
    (gl : g (fE cd.L cd.l) = 0) (gd : IsUnit (g (fE cd.L cd.D)))
    {H : PF cd} {h y z : B}
    (mh : Match (generic cd) g (fE cd.L cd.D) H h)
    (my : Match (generic cd) g (fE cd.L cd.D) cd.genYL y)
    (mz : Match (generic cd) g (fE cd.L cd.D) cd.genZL z)
    (p : ChartRanks.Poly cd.L) (d : Polynomial cd.L)
    (he : aeval ![cd.genYL,cd.genZL] p = Polynomial.aeval cd.genYL d * H) :
    aeval ![y,z] p = Polynomial.aeval y d * h := by
  have mp : Match (generic cd) g (fE cd.L cd.D)
      (aeval ![cd.genYL,cd.genZL] p) (aeval ![y,z] p) := by
    apply Match.eval
    intro i
    fin_cases i
    · exact my
    · exact mz
  have md : Match (generic cd) g (fE cd.L cd.D)
      (Polynomial.aeval cd.genYL d) (Polynomial.aeval y d) := by
    clear he
    induction d using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C,Polynomial.aeval_C]; exact Match.const a
    | add _ _ hf hg => rw [map_add,map_add]; exact hf.add hg
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul (Polynomial.aeval cd.genYL),map_mul (Polynomial.aeval y),Polynomial.aeval_X,Polynomial.aeval_X]
      exact ih.mul my
  rw [he] at mp
  exact agree_unique cd g gl gd mp (md.mul mh)

lemma transport {B : Type} [CommRing B] [Algebra cd.L B]
    (g : ChartRanks.Poly cd.L →ₐ[cd.L] B) (w : Fin cd.n → B)
    (hw : ∀ i, w i * g (fE cd.L cd.D) = g (fE cd.L (cd.r i)))
    (j : Fin cd.n → Fin cd.m) :
    Match (generic cd) g (fE cd.L cd.D)
      (liftMap cd (∑ i,algebraMap cd.F (PF₀ cd)
        (algebraMap cd.R cd.F (X (j i))) * cd.sig cd.F cd.fF_irred i))
      (∑ i, algebraMap cd.L B (scalar cd (j i)) * w i) := by
  have m (i : Fin cd.n) :
      Match (generic cd) g (fE cd.L cd.D) (cd.sig cd.L cd.fL_irred i) (w i) :=
    ⟨1,fE cd.L (cd.r i),by rw [pow_one];exact div_mul_cancel₀ _ (cd.evalC_D_ne_zero cd.L cd.fL_irred),
      by rw [pow_one]; exact hw i⟩
  have t := Match.eval m (∑ i, C (scalar cd (j i)) * X i : MvPolynomial (Fin cd.n) cd.L)
  simp only [map_sum,map_mul,aeval_C,aeval_X] at t
  unfold liftMap
  simp only [map_sum,map_mul,cd.planeFuncMapEq_sig,cd.planeFuncMapEq_algebraMap_scalar]
  exact t

lemma fst_eval (δ : Derivation ℚ L L) (a : L) (d : Polynomial L) :
    (Polynomial.eval₂RingHom (liftD δ) (a,0) d).fst = d.eval a := by
  change ((fstHom L L L).toRingHom.comp (Polynomial.eval₂RingHom (liftD δ) (a,0))) d =
    Polynomial.evalRingHom a d
  congr 1
  ext c
  · change (Polynomial.eval₂ (liftD δ) (a,0) (Polynomial.C c)).fst = Polynomial.eval a (Polynomial.C c)
    erw [Polynomial.eval₂_C,Polynomial.eval_C]
    rfl
  · change (Polynomial.eval₂ (liftD δ) (a,0) Polynomial.X).fst = Polynomial.eval a Polynomial.X
    erw [Polynomial.eval₂_X,Polynomial.eval_X]
    rfl

lemma jet_identity {H : PF cd} {h : Y cd → cd.L} (hh : Agrees cd H h)
    {p : ChartRanks.Poly cd.L} {d : Polynomial cd.L}
    (he : aeval ![cd.genYL,cd.genZL] p = Polynomial.aeval cd.genYL d * H)
    (a b : cd.L) (hd : d.eval a = 0)
    (δ : Derivation ℚ cd.L cd.L) (i : Fin cd.n)
    (hy : ∀ j : Fin cd.n, δ (scalar cd (Fin.castAdd cd.n j)) = 0)
    (hz : ∀ j : Fin cd.n, δ (scalar cd (Fin.natAdd cd.n j)) = if j = i then 1 else 0)
    (u : Y cd) (hu : xy cd 0 u = a) (hv : xy cd 1 u = b) :
    (atZ δ a b (sectionVal cd i u) p).snd =
      (Polynomial.eval₂RingHom (liftD δ) (a,0) d).snd * h u := by
  let B := DualNumber cd.L
  let alg : Algebra cd.L B := (liftD δ).toAlgebra
  let ι := inlHom cd.L cd.L
  let g : ChartRanks.Poly cd.L →ₐ[cd.L] B := aeval ![ι u.val.1,ι u.val.2]
  have gg (q : AList) : g (fE cd.L q) = ι (val cd q u.val) := by
    rw [val,map_aeval]
    unfold g fE
    rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom]
    congr 2
    · exact Subsingleton.elim _ _
    · funext j
      fin_cases j <;> rfl
  have gl : g (fE cd.L cd.l) = 0 := by rw [gg,u.property.1,map_zero]
  have gd : IsUnit (g (fE cd.L cd.D)) := by rw [gg]; exact (isUnit_iff_ne_zero.mpr u.property.2).map ι
  let w := fun j => ι (sectionVal cd j u)
  have hw (j) : w j * g (fE cd.L cd.D) = g (fE cd.L (cd.r j)) := by
    rw [gg,gg,show w j = ι (sectionVal cd j u) from rfl,← map_mul,sectionVal,div_mul_cancel₀ _ u.property.2]
  have mov (j : Fin cd.n → Fin cd.m) :
      (∑ t, algebraMap cd.L B (scalar cd (j t)) * w t) =
        (line cd j u,∑ t, δ (scalar cd (j t)) * sectionVal cd t u) := by
    change (∑ t, liftD δ (scalar cd (j t)) * ι (sectionVal cd t u)) = _
    apply TrivSqZeroExt.ext
    · rw [fst_sum]
      rfl
    · rw [snd_sum]
      change _ = ∑ t, δ (scalar cd (j t)) * sectionVal cd t u
      apply Finset.sum_congr rfl
      intro t _
      rw [snd_prod,show (ι (sectionVal cd t u)).snd = 0 from rfl,mul_zero,zero_add]
      rfl
  have my := transport cd g w hw (Fin.castAdd cd.n)
  have mz := transport cd g w hw (Fin.natAdd cd.n)
  change line cd (Fin.castAdd cd.n) u = a at hu
  change line cd (Fin.natAdd cd.n) u = b at hv
  rw [mov,hu] at my
  rw [mov,hv] at mz
  simp only [hy,zero_mul,Finset.sum_const_zero] at my
  simp only [hz,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at mz
  obtain ⟨j,r,hr,hr'⟩ := hh
  obtain ⟨x,hx⟩ : ∃ x : B, x * g (fE cd.L cd.D) ^ j = g r := by
    obtain ⟨v,hv⟩ := gd.pow j
    exact ⟨g r * ↑(v⁻¹), by rw [← hv,mul_assoc,Units.inv_mul,mul_one]⟩
  have mh : Match (generic cd) g (fE cd.L cd.D) H x := ⟨j,r,hr,hx⟩
  have fx : x.fst = h u := by
    have rg : ∀ q, (g q).fst = points cd q u := by
      intro q
      rw [at_point]
      induction q using MvPolynomial.induction_on with
      | C c => unfold g; rw [aeval_C,aeval_C]; rfl
      | add _ _ h₁ h₂ => rw [map_add,map_add,fst_add,h₁,h₂]
      | mul_X p i hp =>
        rw [map_mul,map_mul,fst_mul,hp,aeval_X]
        rw [aeval_X]
        fin_cases i <;> rfl
    have e := congrArg TrivSqZeroExt.fst hx
    rw [fst_mul,fst_pow,rg,rg,← hr',Pi.mul_apply,Pi.pow_apply,points_val] at e
    exact mul_right_cancel₀ (pow_ne_zero _ u.property.2) e
  have e := substitute cd g gl gd mh my mz p d he
  change atZ δ a b (sectionVal cd i u) p = Polynomial.eval₂RingHom (liftD δ) (a,0) d * x at e
  have ed : (Polynomial.eval₂RingHom (liftD δ) (a,0) d).fst = 0 := by
    exact (fst_eval δ a d).trans hd
  rw [e,snd_prod,ed,fx,zero_mul,zero_add]

theorem derivative {H : PF cd} {h : Y cd → cd.L} (hh : Agrees cd H h)
    {p : ChartRanks.Poly cd.L} {d : Polynomial cd.L}
    (he : aeval ![cd.genYL,cd.genZL] p = Polynomial.aeval cd.genYL d * H)
    {a b : cd.L} (hd : d.eval a = 0)
    {u v : Y cd} (hne : u ≠ v)
    (hu : xy cd 0 u = a) (hu' : xy cd 1 u = b)
    (hv : xy cd 0 v = a) (hv' : xy cd 1 v = b)
    (hs : h u = h v) : aeval ![a,b] (pderiv 1 p) = 0 := by
  obtain ⟨i,hi⟩ := separate hne
  let e : Fin cd.m → cd.L := Fin.addCases (m := cd.n) (n := cd.n)
    (fun _ => 0) (fun j => if j = i then 1 else 0)
  obtain ⟨δ,hδ⟩ := vary cd e
  have m := jet_identity cd hh he a b hd δ i
    (fun j => by rw [hδ]; simp [e]) (fun j => by rw [hδ]; simp only [e,Fin.addCases_right])
  have r := (evaluate δ a b (sectionVal cd i u) (sectionVal cd i v) p).2
  rw [m u hu hu',m v hv hv',hs,sub_self] at r
  exact (mul_eq_zero.mp r.symm).resolve_left (sub_ne_zero.mpr hi)

end NodalJet
