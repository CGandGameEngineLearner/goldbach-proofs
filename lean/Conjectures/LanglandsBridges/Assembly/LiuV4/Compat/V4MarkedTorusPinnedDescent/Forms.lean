-- Adapted from the community proof Conjectures.LanglandsBridges.V4MarkedTorusPinnedDescent.Forms in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 00e81ec099e76cf3b24c40146cfc63b904ef87ce.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Weyl
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.V4MarkedTorusPinnedDescent.Point
import Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions

noncomputable section
namespace RootOver
open MvPolynomial Orbit4 PinnedJet
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {a : Xr r}

lemma lin_mul {K : Subfield k} (L : k →ₗ[K] K) {x : k} (hx : x ∈ K) (z : k) :
    (L (x*z) : k) = x * (L z : k) :=
  congrArg (fun v : K => (v : k)) (map_smul L (⟨x,hx⟩ : K) z)

lemma lin_jet {I : Type} {K : Subfield k} (L : k →ₗ[K] K)
    (x : I → k) (hx : ∀ i, x i ∈ K) (v : I → k) (f : MvPolynomial I K) :
    eval x (MvPolynomial.map K.subtype f) ∈ K ∧
    jet x (fun i => (L (v i) : k)) (MvPolynomial.map K.subtype f) =
    (L (jet x v (MvPolynomial.map K.subtype f)) : k) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C,eval_C,jet_C,jet_C,map_zero]
    exact ⟨c.property,rfl⟩
  | add p q hp hq =>
    rw [map_add,map_add,jet_add,jet_add,hp.2,hq.2,L.map_add]
    exact ⟨add_mem hp.1 hq.1,rfl⟩
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.map_X,map_mul,eval_X,jet_mul,jet_mul,jet_X,jet_X,
      eval_X,hp.2,L.map_add]
    refine ⟨mul_mem hp.1 (hx i),?_⟩
    rw [Subfield.coe_add,lin_mul L hp.1,mul_comm _ (x i),mul_comm _ (x i),lin_mul L (hx i)]

lemma coeff_from {I : Type} (K : Subfield k) (f : MvPolynomial I k)
    (hf : ∀ d, f.coeff d ∈ K) : ∃ g : MvPolynomial I K, MvPolynomial.map K.subtype g = f := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro x hx
  obtain ⟨m,_,e⟩ := mem_coeffs_iff.mp hx
  exact ⟨⟨_,hf m⟩,e.symm⟩

lemma sepPin (K : Subfield k)
    (hK : ∀ f : MP k n, (∀ x ∈ G, eval (point x) f = 0) →
      f ∈ Ideal.span {q : MP k n | (∀ x ∈ G, eval (point x) q = 0) ∧ ∀ d, q.coeff d ∈ K})
    (ha : ∃ t, pinning G w a t) : ∃ t, pinning G w a t ∧ ∀ i j, t i j ∈ K := by
  obtain ⟨t,ht,hw,hp⟩ := ha
  obtain ⟨i,j,hij⟩ : ∃ i j, t i j ≠ 0 := by
    by_contra! e
    exact ht (Matrix.ext e)
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero K hij
  let z : Sq k n := Matrix.of fun i j => (L (t i j) : k)
  refine ⟨z,⟨?_,?_,?_⟩,fun i j => (L (t i j)).property⟩
  · intro he
    apply hL
    exact Subtype.ext (congrArg (fun a : Sq k n => a i j) he)
  · intro u v hn
    apply hw u v
    intro hz
    exact hn (by simp [z,hz])
  · have hb (l : Idx n) : base k n l ∈ K := by
      rcases l with ⟨b,u,v⟩
      cases b <;> simp [base,point,Matrix.one_apply] <;> split <;> simp
    have hd : dir z = fun i => (L (dir t i) : k) := by
      funext l
      rcases l with ⟨b,u,v⟩
      cases b <;> simp [dir,z]
    intro f hf
    suffices eval (base k n) f = 0 ∧ jet (base k n) (dir z) f = 0 from this.2
    have hspan := hK f hf
    clear hf
    induction hspan using Submodule.span_induction with
    | mem q hq =>
      have hqs := hq.1
      obtain ⟨q',rfl⟩ := coeff_from K q hq.2
      refine ⟨hqs 1 G.one_mem,?_⟩
      rw [hd,(lin_jet L _ hb (dir t) q').2,hp _ hqs,map_zero]
      rfl
    | zero => simp [jet]
    | add f g _ _ hf hg => simp [jet_add,hf.1,hf.2,hg.1,hg.2]
    | smul c f _ hf => simp [smul_eq_mul,jet_mul,hf.1,hf.2]

end RootOver
end
namespace RootOver
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle PinRigidity PinOpen FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {k:Type} [Field k] {n m r:ℕ} {K:Subfield k} {G:Subgroup (Sq k n)ˣ}
  {w:Fin n → Xr r} {D:Finset (Xr r × Xr r)} {T:TorusChart r G} {a b:Xr r}
  {U V:k→G} {Y:Sq k n}

lemma field_of_dual {x:k} (h:∀ f:k →ₗ[K] k, f 1=0 → f x=0) : x ∈ K := by
  by_contra hx
  have hn : x ∉ Submodule.span K ({1}:Set k) := by
    intro hm
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hm
    change a.val * 1 ∉ K at hx
    exact hx (K.mul_mem a.property K.one_mem)
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have he : f 1 = 0 := hk (Submodule.subset_span (Set.mem_singleton 1))
  exact hf (Subtype.ext (h ((Algebra.linearMap K k).comp f) (by simp [he])))

lemma dleft (f:k →ₗ[K] k) {x:k} (hx:x ∈ K) (y:k) : f (x*y)=x*f y :=
  f.map_smul (⟨x,hx⟩:K) y

lemma dright (f:k →ₗ[K] k) (x:k) {y:k} (hy:y ∈ K) : f (x*y)=f x*y := by
  rw [mul_comm, dleft f hy, mul_comm]

lemma dz (f:k →ₗ[K] k) (h:f 1=0) {x:k} (hx:x∈K) : f x=0 := by
  simpa [h] using dleft f hx 1

lemma dprod (f:k →ₗ[K] k) (h:f 1=0) {d:ℕ} (hd:0<d)
    {p q:Polynomial k} (hp:∀ m<d,p.coeff m∈K) (hq:∀ m<d,q.coeff m∈K) :
    f ((p*q).coeff d) = p.coeff 0*f (q.coeff d)+f (p.coeff d)*q.coeff 0 := by
  rw [Polynomial.coeff_mul,map_sum]
  calc
    _ = ∑ s ∈ Finset.HasAntidiagonal.antidiagonal d,
        ((if s=(0,d) then p.coeff 0*f (q.coeff d) else 0) +
         (if s=(d,0) then f (p.coeff d)*q.coeff 0 else 0)) := by
      apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ hmem
      change f (p.coeff i * q.coeff j) = _
      have he : i+j=d := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      by_cases hi:i=0
      · subst i
        rw [zero_add] at he
        subst j
        simp [dleft f (hp 0 hd),hd.ne,hd.ne']
      by_cases hj:j=0
      · subst j
        rw [add_zero] at he
        subst i
        simp [dright f _ (hq 0 hd),hd.ne,hd.ne']
      simp [hi,hj,dz f h (K.mul_mem (hp i (by omega)) (hq j (by omega)))]
    _ = _ := by simp [Finset.sum_add_distrib]

lemma dpoly {ι:Type} (f:k →ₗ[K] k) (h:f 1=0) {d:ℕ} (hd:0<d)
    (P:ι→Polynomial k) (hp:∀ i,∀ m<d,(P i).coeff m∈K)
    (q:MvPolynomial ι K) :
    let Q := MvPolynomial.map K.subtype q
    let R := eval₂ Polynomial.C P Q
    let z := fun i => (P i).coeff 0
    let Z := fun i => f ((P i).coeff d)
    R.coeff 0 = eval z Q ∧ (∀ m<d,R.coeff m∈K) ∧ f (R.coeff d) = jet z Z Q := by
  induction q using MvPolynomial.induction_on with
  | C x =>
    simp only [map_C,eval₂_C,Polynomial.coeff_C, eval_C, jet_C]
    simp [hd.ne']
    intro m _
    split <;> [exact x.property;exact K.zero_mem]
  | add p q ip iq =>
    dsimp only at *
    rw [map_add,eval₂_add,map_add,jet_add]
    simp only [Polynomial.coeff_add, map_add, ip.1,iq.1,ip.2.2,iq.2.2]
    exact ⟨trivial,fun m hm => K.add_mem (ip.2.1 m hm) (iq.2.1 m hm),trivial⟩
  | mul_X p i ip =>
    dsimp only at *
    rw [map_mul, map_X, eval₂_mul, eval₂_X, map_mul, eval_X, jet_mul, jet_X, eval_X,
      Polynomial.mul_coeff_zero,dprod f h hd ip.2.1 (hp i),ip.1,ip.2.2]
    refine ⟨rfl,?_,rfl⟩
    intro m hm
    rw [Polynomial.coeff_mul]
    apply K.sum_mem
    rintro ⟨s,t⟩ hst
    have he : s+t=m := Finset.HasAntidiagonal.mem_antidiagonal.mp hst
    exact K.mul_mem (ip.2.1 s (by omega)) (hp i t (by omega))


lemma peval {I:Type} (P:I→Polynomial k) (q:MvPolynomial I k) (x:k) :
    (MvPolynomial.eval₂ Polynomial.C P q).eval x =
      MvPolynomial.eval (fun i => (P i).eval x) q := by
  change Polynomial.evalRingHom x _ = _
  rw [MvPolynomial.hom_eval₂]
  have H : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id k := by
    ext y
    simp
  rw [H]
  rfl

lemma tangent_coeff [Infinite k] (K : Subfield k)
    (hK : ∀ q : MP k n, (∀ x ∈ G, eval (point x) q = 0) →
      q ∈ Ideal.span {q : MP k n | (∀ x ∈ G, eval (point x) q = 0) ∧ ∀ d, q.coeff d ∈ K})
    {P:Idx n→Polynomial k} (he:∀ x i,(P i).eval x=point (U x).val i) (hu:U 0=1)
    {d:ℕ} (hd:0<d) (hp:∀ i,∀ m<d,(P i).coeff m∈K)
    (f:k →ₗ[K] k) (h:f 1=0) :
    Orbit4.tangent G (fun i => f ((P i).coeff d)) := by
  have hz : (fun i => (P i).coeff 0) = base k n := by
    funext i
    rw [Polynomial.coeff_zero_eq_eval_zero, he, hu]
    rfl
  intro q hq
  change jet (base k n) _ _ = _
  suffices eval (base k n) q = 0 ∧ jet (base k n) (fun i => f ((P i).coeff d)) q = 0 from this.2
  have hspan := hK q (fun x hx => hq ⟨x,hx⟩)
  clear hq
  induction hspan using Submodule.span_induction with
  | mem q hq =>
    have hv := hq.1
    have ez : eval₂ Polynomial.C P q = 0 := by
      apply Polynomial.funext
      intro x
      rw [peval,funext (he x),Polynomial.eval_zero]
      exact hv _ (U x).property
    obtain ⟨q',rfl⟩ := coeff_from K q hq.2
    refine ⟨hv 1 G.one_mem,?_⟩
    rw [← hz,← (dpoly f h hd P hp q').2.2,ez,Polynomial.coeff_zero,map_zero]
  | zero => simp [jet]
  | add f g _ _ hf hg => simp [jet_add,hf.1,hf.2,hg.1,hg.2]
  | smul c f _ hf => simp [smul_eq_mul,jet_mul,hf.1,hf.2]


set_option maxHeartbeats 1100000 in
lemma pos [IsAlgClosed k] (K : Subfield k)
    (hK : ∀ q : MP k n, (∀ x ∈ G, eval (point x) q = 0) →
      q ∈ Ideal.span {q : MP k n | (∀ x ∈ G, eval (point x) q = 0) ∧ ∀ d, q.coeff d ∈ K})
    (hG : Model G w D) (ht : ∀ t, (T.t t).val = tor w t)
    (hu:RootMap T G a (fun x => (U x).val))
    (hi:Initial U Y) (hy:∀ i j, Y i j ∈ K) :
    ∀ s ∈ K, ∀ i j,(U s).val.val i j ∈ K := by
  obtain ⟨A,g,_,_,_,hc,hg⟩ := from_rootMap hu
  have hu0 : U 0 = 1 := Subtype.ext hu.2.1
  have hp : ∀ s, (U s).val = plug s g := fun s => (hg s).symm
  let P : Idx n → Polynomial k := ST.vec g
  have hev (s:k) (i:Idx n) : (P i).eval s = point (U s).val i := by
    rw [← FL.aeval_scalar, hp]
    exact (ST.vec_map (Polynomial.aeval (R:=k) s).toRingHom g i).symm
  have hfirst (i:Idx n) : (P i).coeff 1 = dir Y i := by
    obtain ⟨Q,hQ,hj⟩ := hi
    have he : Q i = PinLines.curveCoords g i := by
      apply MvPolynomial.funext
      intro s
      exact (hQ s i).trans (PinLines.along_plug hp s i).symm
    have hh := hj i
    rw [he,PinLines.onevar_jet,PinLines.curveCoords,AlgEquiv.apply_symm_apply] at hh
    exact hh
  have ha (d:ℕ) : ∀ i,(P i).coeff d ∈ K := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
    intro i
    by_cases hd:d=0
    · rw [hd,Polynomial.coeff_zero_eq_eval_zero,hev,hu0]
      rcases i with ⟨b,u,v⟩
      cases b <;> simp [point,Matrix.one_apply] <;> split <;> simp
    by_cases hd1:d=1
    · rw [hd1,hfirst]
      rcases i with ⟨b,u,v⟩
      cases b <;> simp [dir,hy]
    apply field_of_dual
    intro f hf
    let v := fun i => f ((P i).coeff d)
    have hv : Orbit4.tangent G v := tangent_coeff K hK hev hu0 (by omega)
      (fun j e he => ih e he j) f hf
    have he : v = dir (Orbit4.mat v true) := Orbit4.vector_dir hv
    by_contra hn
    have hne : Orbit4.mat v true ≠ 0 := by
      intro e
      apply hn
      change v i = 0
      rw [he,e]
      rcases i with ⟨b,u,z⟩
      cases b <;> simp [dir]
    have hpin : pinning G w (d • a) (Orbit4.mat v true) := by
      refine ⟨hne,?_,?_⟩
      · intro i j hij
        apply (PinMatrix.weight_iff T.t ht (d • a) _).mpr (cmat_weight hc.eqv d) i j
        intro hz
        apply hij
        change f (cmat g.val d i j) = 0
        rw [hz,map_zero]
      · intro q hq
        rw [← he]
        exact hv _ (fun x => hq x.val x.property)
    obtain ⟨hnz,hm,hw⟩ := (PinLines.pin_iff ht).mp hpin
    have gr := PinLines.geom hG
    exact no_multiple hu gr.2.1 gr.1 (stable_of_le T.inside) (PinLines.full gr hu)
      d (by omega) ⟨_,hm,hnz,hw⟩
  intro s hs i j
  change point (U s).val (true,i,j) ∈ K
  rw [← hev, Polynomial.as_sum_range_C_mul_X_pow (P (true,i,j)),Polynomial.eval_finsetSum]
  apply K.sum_mem
  intro d _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact K.mul_mem (ha d _) (K.pow_mem hs _)


open PinPeel

lemma high_mul {X Y:Sq k n} {i j:ℕ}
    (hx:High w b i X) (hy:High w b j Y) : High w b (i+j) (X*Y) := by
  intro u v hn
  by_contra hc
  apply hn
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h:X u t=0
  · rw [h,zero_mul]
  by_cases g:Y t v=0
  · rw [g,mul_zero]
  have h1 := hx _ _ h
  have h2 := hy _ _ g
  rw [← sub_add_sub_cancel (w u) (w t) (w v),pair_add] at hc
  omega

lemma ray_hi [IsAlgClosed k] (ht : ∀ t, (T.t t).val = tor w t)
    (hu:RootMap T G a (fun x => (U x).val)) (hab:pairing a b=2) (s:k) :
    High w b 2 ((U s).val.val - 1) := by
  have h : pairing a b = ((2:ℕ):ℤ) := hab
  obtain ⟨A,ha,hA⟩ := PinPeel.leading ht hu (by omega) h
  exact PinPeel.root_high ha h (hA s)

lemma ray_zero [IsAlgClosed k] (ht : ∀ t, (T.t t).val = tor w t)
    (hu:RootMap T G a (fun x => (U x).val)) (hab:pairing a b=2) (s:k) :
    High w b 0 ((U s).val.val) := by
  intro i j hn
  by_cases he : i = j
  · subst j
    simp [pairing]
  have h := ray_hi ht hu hab s i j (by simpa [Matrix.one_apply,he] using hn)
  omega

lemma ray_inv (hu:RootMap T G a (fun x => (U x).val)) (s:k) :
    (U (-s)).val = (U s).val⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hu.2.2.1,neg_add_cancel,hu.2.1]

lemma block_zero [IsAlgClosed k] (ht : ∀ t, (T.t t).val = tor w t)
    {N:(Sq k n)ˣ}
    (he:∀ t, ∃ s, N * T.t t * N⁻¹ = T.t s)
    (f:k →ₗ[K] k) : High w b 0 (N.inv * N.val.map f) := by
  have hw : weight T 0 (N.inv * N.val.map f) := by
    intro t
    obtain ⟨s,hs⟩ := he t
    have ha : N.val * (T.t t).val = (T.t s).val * N.val :=
      congrArg Units.val (by rw [← hs,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]: N * T.t t = T.t s * N)
    have hb : (T.t t).val * N.inv = N.inv * (T.t s).val :=
      congrArg Units.val (by rw [← hs,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]:
        T.t t * N⁻¹ = N⁻¹ * T.t s)
    have hc : N.val.map f * (T.t t).val = (T.t s).val * N.val.map f := by
      apply Matrix.ext
      intro i j
      rw [ht,ht] at ha ⊢
      have h := congrArg (fun A => A i j) ha
      simp only [tor,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.map_apply] at h ⊢
      by_cases ha : N.val i j = 0
      · simp [ha]
      rw [mul_comm _ (N.val i j)] at h
      rw [mul_left_cancel₀ ha h, mul_comm]
    have he1 : ST.ev (0 : Xr r) t = 1 := by simp [ST.ev,wtEval]
    rw [he1,one_smul,← mul_assoc,hb,mul_assoc N.inv,← hc,
      ← mul_assoc N.inv,mul_assoc,Units.mul_inv, mul_one]
  intro i j hn
  rw [(PinMatrix.weight_iff T.t ht 0 _).mpr hw i j hn]
  simp [pairing]

lemma fmleft (f:k →ₗ[K] k) {X Y:Sq k n} (hx:∀ i j,X i j∈K) :
    (X*Y).map f = X*Y.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, dleft f (hx _ _)]

lemma fmright (f:k →ₗ[K] k) {X Y:Sq k n} (hy:∀ i j,Y i j∈K) :
    (X*Y).map f = X.map f*Y := by
  ext i j
  simp [Matrix.mul_apply, map_sum, dright f _ (hy _ _)]


set_option maxHeartbeats 900000 in
lemma neg [IsAlgClosed k] (K : Subfield k) (ht : ∀ t, (T.t t).val = tor w t)
    (h : PinFlag.FullPair T w a b Y U V)
    (hu:∀ s ∈ K, ∀ i j,(U s).val.val i j ∈ K) :
    ∀ s ∈ K, ∀ i j,(V s).val.val i j ∈ K := by
  intro s hs i j
  by_cases h0 : s=0
  · rw [h0,h.data.neg.zero]
    simp [Matrix.one_apply]
    split <;> simp
  apply field_of_dual
  intro f hf
  let q:kˣ := Units.mk0 (-s⁻¹) (by simp [h0])
  have hq : q.val ∈ K := K.neg_mem (K.inv_mem hs)
  have hq' : -q.val⁻¹ = s := by simp [q]
  let N := (PinTurns.turn U V q).val
  let u := (U q.val).val
  let v := (V s).val
  have hN : N = u*v*u := by simp [N,u,v,PinTurns.turn,hq']
  have hz : High w b 0 (N.inv * N.val.map f) :=
    block_zero ht (fun t => ⟨_,h.reflect q t⟩) f
  have hx : High w b 0 u.val := ray_zero ht h.pos h.pair _
  have hi : High w b 0 u.inv := by
    change High w b 0 (u⁻¹).val
    dsimp only [u]
    rw [← ray_inv h.pos]
    exact ray_zero ht h.pos h.pair _
  have hh : u.val * (N.inv * N.val.map f) * u.inv = v.inv * v.val.map f := by
    have hm : N.val.map f = u.val * v.val.map f * u.val := by
      rw [hN, Units.val_mul,Units.val_mul,fmright f (hu _ hq),fmleft f (hu _ hq)]
    rw [hm,hN]
    change u.val * ((u.inv * (v.inv * u.inv)) * (u.val * v.val.map f * u.val)) * u.inv =
      v.inv * v.val.map f
    simp [← mul_assoc]
  have hh' : High w b 0 (v.inv * v.val.map f) := hh ▸ high_mul (high_mul hx hz) hi
  have hab : pairing (-a) (-b) = 2 := by simpa [pairing] using h.pair
  have hy : High w (-b) 0 v.inv := by
    change High w (-b) 0 (v⁻¹).val
    dsimp only [v]
    rw [← ray_inv h.neg]
    exact ray_zero ht h.neg hab _
  have hm : High w (-b) 2 (v.val.map f) := by
    intro x y hn
    apply ray_hi ht h.neg hab s x y
    intro he
    rw [Matrix.sub_apply,sub_eq_zero] at he
    apply hn
    change f ((V s).val.val x y) = _
    rw [he]
    apply dz f hf
    simp [Matrix.one_apply]
    split <;> simp
  have he0 : v.inv * v.val.map f = 0 := by
    ext x y
    rw [Matrix.zero_apply]
    by_contra hc
    have h1 := hh' _ _ hc
    have h2 := high_mul hy hm _ _ hc
    rw [show pairing (w x-w y) (-b) = -pairing (w x-w y) b by
      simp [pairing,Finset.sum_neg_distrib]] at h2
    omega
  have he := congrArg (fun A => v.val * A) he0
  simp only [← mul_assoc, v.val_inv,one_mul,mul_zero] at he
  exact congrArg (fun A => A i j) he

end
end RootOver
namespace RootOver
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle PinRigidity PinOpen FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {k:Type} [Field k] {n m r:ℕ} {K:Subfield k} {G:Subgroup (Sq k n)ˣ}
  {w:Fin n → Xr r} {D:Finset (Xr r × Xr r)} {T:TorusChart r G} {a b:Xr r}
  {U V:k→G} {Y:Sq k n}


lemma cut_poly {I : Type} (K : Subfield k) (P : MvPolynomial I k) :
    ∃ Q : MvPolynomial I k, (∀ j, Q.coeff j ∈ K) ∧
      ∀ x : I → k, (∀ i, x i ∈ K) → eval x P ∈ K → eval x Q = eval x P := by
  classical
  let e := Algebra.linearMap K k
  obtain ⟨π,hπ⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K k).injective)
  let R : MvPolynomial I K := ∑ d ∈ P.support, monomial d (π (P.coeff d))
  refine ⟨MvPolynomial.map K.subtype R,fun j => ?_,fun x hx hp => ?_⟩
  · rw [coeff_map]
    exact (R.coeff j).property
  have he : ((π (eval x P) : K) : k) = eval x P :=
    congrArg Subtype.val (DFunLike.congr_fun hπ ⟨_,hp⟩)
  rw [← he]
  change _ = K.subtype (π (eval x P))
  rw [eval_eq x P]
  simp only [R,map_sum,map_monomial,eval_monomial,Finsupp.prod]
  apply Finset.sum_congr rfl
  intro d _
  let u : K := ⟨∏ i ∈ d.support, x i ^ d i,
    K.prod_mem (fun i _ => K.pow_mem (hx i) _)⟩
  have h : π (P.coeff d * u.val) = u * π (P.coeff d) := by
    rw [mul_comm]
    exact π.map_smul u _
  change (π (P.coeff d) : k) * u.val = ((π (P.coeff d * u.val) : K) : k)
  rw [h]
  exact mul_comm _ _

lemma rayHull [Infinite K] (D : Subgroup (Sq k n)ˣ) {L : Set G}
    (hu : Ray L U) (he : ∀ s ∈ K, (U s).val ∈ D) (t : k) : (U t).val ∈ PinDense.hull D := by
  intro p hp
  obtain ⟨P,hP⟩ := hu.poly
  have h (s : Unit → k) :
      eval s (bind₁ P p) = PinDense.ev p (U (s ())).val := by
    rw [eval_bind]
    simp only [show ∀ i, eval s (P i) = point (U (s ())).val i from hP s]
    rfl
  have hz : bind₁ P p = 0 := by
    apply MvPolynomial.funext_set (fun _ => (K : Set k)) (fun _ => Set.infinite_coe_iff.mp inferInstance)
    intro s hs
    rw [h,hp _ (he _ (hs () (Set.mem_univ _))),map_zero]
  exact (h (fun _ => t)).symm.trans (by rw [hz,map_zero])

def unitOver (K : Subfield k) (t : Fin r → Kˣ) : Fin r → kˣ :=
  fun i => Units.map K.subtype.toMonoidHom (t i)

lemma unitOver_wt (K : Subfield k) (x : Xr r) (t : Fin r → Kˣ) :
    (wtEval x (unitOver K t)).val = K.subtype (PI.CQ.character x t).val := by
  change (∏ i, (Units.map K.subtype.toMonoidHom (t i)) ^ x i).val =
    (Units.map K.subtype.toMonoidHom (∏ i, (t i) ^ x i)).val
  rw [map_prod]
  simp_rw [map_zpow]

lemma torHull [Infinite K] (D : Subgroup (Sq k n)ˣ)
    (he : ∀ t : Fin r → Kˣ, T.t (unitOver K t) ∈ D) (t : Fin r → kˣ) :
    T.t t ∈ PinDense.hull D := by
  intro p hp
  obtain ⟨s,c,hc⟩ := FL.reg_torus T (fun x => PinDense.ev p x.val) ⟨p,fun _ => rfl⟩
  let χ := fun a : Xr r => K.subtype.toMonoidHom.comp (PI.CQ.charHom K a)
  have hi : Function.Injective χ := by
    intro a b hab
    exact PI.CQ.character_unique (K:=K) fun t => K.subtype_injective (DFunLike.congr_fun hab t)
  have li := (linearIndependent_monoidHom (Fin r → Kˣ) k).comp χ hi
  have hc0 : ∀ a ∈ s, c a = 0 := by
    apply linearIndependent_iff'.mp li s c
    ext z
    have h := (hc (unitOver K z)).symm.trans (hp _ (he z))
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    simp_rw [unitOver_wt] at h
    exact h
  change PinDense.ev p (torusMon T t).val = _
  refine (hc t).trans ?_
  exact Finset.sum_eq_zero fun a ha => by rw [hc0 a ha,zero_mul]

def rawGroup (K : Subfield k) (n : ℕ) : Subgroup (Sq k n)ˣ :=
  (Units.map (K.subtype.mapMatrix : Sq K n →+* Sq k n).toMonoidHom).range

lemma raw_iff (K : Subfield k) (x : (Sq k n)ˣ) :
    x ∈ rawGroup K n ↔ ∀ i j, x.val i j ∈ K := by
  constructor
  · rintro ⟨z,rfl⟩ i j
    exact (z.val i j).property
  · intro h
    let z : Sq K n := Matrix.of fun i j => ⟨_,h i j⟩
    have hz : z.map K.subtype = x.val := rfl
    have hi : IsUnit z := by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      intro hn
      have hne := ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero
      apply hne
      rw [← hz]
      change (K.subtype.mapMatrix z).det = 0
      rw [← RingHom.map_det,hn,map_zero]
    exact ⟨hi.unit,Units.ext hz⟩

lemma raw_pt {x : (Sq k n)ˣ} (h : x ∈ rawGroup K n) (i : Idx n) : point x i ∈ K := by
  rcases i with ⟨_|_,i,j⟩
  · exact (raw_iff _ _).mp ((rawGroup K n).inv_mem h) i j
  · exact (raw_iff _ _).mp h i j

lemma raw_tor {x : (Sq k n)ˣ} (t : Fin r → Kˣ) (h : x.val = tor w (unitOver K t)) :
    x ∈ rawGroup K n := by
  rw [raw_iff,h]
  intro i j
  by_cases h : i = j
  · subst j
    rw [tor,Matrix.diagonal_apply_eq]
    change (wtEval (w i) (unitOver K t)).val ∈ K
    rw [unitOver_wt]
    exact (PI.CQ.character (w i) t).val.property
  · simp [tor,h]

set_option maxHeartbeats 1000000 in
lemma genOver [IsAlgClosed k] [Infinite K] {H:Subgroup (Sq k m)ˣ} {v:Fin m → Xr r}
    {S:TorusChart r H} {Δ:Finset (Xr r)} {d:Xr r → Xr r}
    {p:Xr r → Sq k n} {q:Xr r → Sq k m}
    {U V:Xr r → k → G} {Y Z:Xr r → k → H}
    {f:G →* H} {P:Idx m → MP k n}
    (ht : ∀ t,(T.t t).val = tor w t) (_hs : ∀ t,(S.t t).val = tor v t)
    (hp : ∀ x ∈ Δ, PinFlag.FullPair T w x (d x) (p x) (U x) (V x))
    (_hq : ∀ x ∈ Δ, PinFlag.FullPair S v x (d x) (q x) (Y x) (Z x))
    (huv : ∀ x ∈ Δ, ∀ s ∈ K, (∀ i j,(U x s).val.val i j ∈ K) ∧ (∀ i j,(V x s).val.val i j ∈ K))
    (hyz : ∀ x ∈ Δ, ∀ s ∈ K, (∀ i j,(Y x s).val.val i j ∈ K) ∧ (∀ i j,(Z x s).val.val i j ∈ K))
    (hP : ∀ (x : G) i, MvPolynomial.eval (point x.val) (P i) = point (f x).val i)
    (hT : ∀ (t : Fin r → kˣ) (x : G), x.val.val = tor w t → (f x).val.val = tor v t)
    (hU : ∀ x ∈ Δ, ∀ s, f (U x s) = Y x s)
    (hV : ∀ x ∈ Δ, ∀ s, f (V x s) = Z x s)
    (hd : ∀ F : MP k n, (∀ g ∈ Subgroup.closure (generators (TSet G w) Δ U V),
      eval (point g.val) F = 0) → ∀ g : G, eval (point g.val) F = 0) :
    ∃ Q:Idx m → MP k n, (∀ i d,(Q i).coeff d ∈ K) ∧
      ∀ (x : G) i, eval (point x.val) (Q i) = point (f x).val i := by

  classical
  choose Q hc he using fun i => cut_poly K (P i)
  let E := (rawGroup K n).comap G.subtype ⊓ (rawGroup K m).comap (H.subtype.comp f)
  let A := E.map G.subtype
  have inc (x : G) (hx : x.val ∈ rawGroup K n) (hy : (f x).val ∈ rawGroup K m) :
      x.val ∈ A := ⟨x,⟨hx,hy⟩,rfl⟩
  have hgen : Subgroup.closure (generators (TSet G w) Δ U V) ≤
      (PinDense.hull A).comap G.subtype := by
    rw [Subgroup.closure_le]
    rintro z (⟨t,htz⟩|⟨x,hx,t,rfl|rfl⟩)
    · change z.val ∈ PinDense.hull A
      rw [show z.val = T.t t from Units.ext (htz.trans (ht t).symm)]
      apply torHull (K:=K) A _ t
      intro l
      let y := torusMon T (unitOver K l)
      have hty : y.val.val = tor w (unitOver K l) := ht _
      exact inc y (raw_tor l hty) (raw_tor l (hT _ y hty))
    · apply rayHull (K:=K) A (hp x hx).data.pos _ t
      intro l hl
      apply inc
      · exact (raw_iff _ _).mpr (huv x hx l hl).1
      · rw [hU x hx]
        exact (raw_iff _ _).mpr (hyz x hx l hl).1
    · apply rayHull (K:=K) A (hp x hx).data.neg _ t
      intro l hl
      apply inc
      · exact (raw_iff _ _).mpr (huv x hx l hl).2
      · rw [hV x hx]
        exact (raw_iff _ _).mpr (hyz x hx l hl).2
  refine ⟨Q,hc,?_⟩
  intro x i
  rw [← hP,← sub_eq_zero,← map_sub]
  apply hd
  intro z hz
  have hzm : z.val ∈ PinDense.hull A := hgen hz
  apply hzm
  rintro _ ⟨y,hy,rfl⟩
  change eval (point y.val) (Q i - P i) = 0
  rw [map_sub,sub_eq_zero]
  exact he i _ (raw_pt hy.1) (by rw [hP]; exact raw_pt hy.2 i)

end
end RootOver

namespace RootOver
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle PinRigidity PinOpen FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {k:Type} [Field k] {n m r:ℕ} {K:Subfield k} {G:Subgroup (Sq k n)ˣ}
  {w:Fin n → Xr r} {D:Finset (Xr r × Xr r)} {T:TorusChart r G} {a b:Xr r}
  {U V:k→G} {Y:Sq k n}

open TwoPins
variable {H : Subgroup (Sq k m)ˣ} {v : Fin m → Xr r}
  {R : Finset (Xr r × Xr r)} {p : Xr r → Sq k n} {q : Xr r → Sq k m}

def PolyK (K:Subfield k) (e:G → H) :=
  ∀ i, ∃ f : MP k n, (∀ d, f.coeff d ∈ K) ∧ ∀ x : G, eval (point x.val) f = point (e x).val i

set_option maxHeartbeats 1600000 in
lemma oneWay [IsAlgClosed k] (K:Subfield k) [Infinite K]
    (hG : Model G w R) (hH : Model H v R)
    (h : Xr r) (hr : ∀ x ∈ R, PinCheck.dot x.1 h ≠ 0)
    (hKG : ∀ f : MP k n, (∀ x ∈ G, eval (point x) f = 0) →
      f ∈ Ideal.span {f : MP k n | (∀ x ∈ G, eval (point x) f = 0) ∧ ∀ d, f.coeff d ∈ K})
    (hKH : ∀ f : MP k m, (∀ x ∈ H, eval (point x) f = 0) →
      f ∈ Ideal.span {f : MP k m | (∀ x ∈ H, eval (point x) f = 0) ∧ ∀ d, f.coeff d ∈ K})
    (ha : ∀ x ∈ (PinHeight.chosen R h).image Prod.fst, pinning G w x (p x) ∧ ∀ i j, p x i j ∈ K)
    (hb : ∀ x ∈ (PinHeight.chosen R h).image Prod.fst, pinning H v x (q x) ∧ ∀ i j, q x i j ∈ K) :
    let D := (PinHeight.chosen R h).image Prod.fst
    Rigid G w D p ∧ ∃ e : G →* H, Maps w v D p q 1 e ∧ PolyK K e := by
  classical
  let D := (PinHeight.chosen R h).image Prod.fst
  obtain ⟨T,ht⟩ := PinLines.torus hG
  obtain ⟨S,hs⟩ := PinLines.torus hH
  have hr1 := (PinHeight.primary hG ht h hr).1
  have hr2 := (PinHeight.primary hH hs h hr).1
  have e1 := PinExtreme.primary_iff hG ht h hr
  have e2 := PinExtreme.primary_iff hH hs h hr
  have pick (x : Xr r) : ∃ y, x ∈ D → (x,y) ∈ R := by
    by_cases hx : x ∈ D
    · obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      simp only [PinHeight.chosen,Finset.mem_filter] at hu
      exact ⟨j,fun _ => hu.1.1⟩
    · exact ⟨0,fun hv => False.elim (hx hv)⟩
  choose d hd using pick
  obtain ⟨U,V,hp⟩ := PinFlag.family hG ht d hd p (fun x hx => (ha x hx).1)
  obtain ⟨Y,Z,hq⟩ := PinFlag.family hH hs d hd q (fun x hx => (hb x hx).1)
  obtain ⟨e,P,hP,hT,hU,hV⟩ := IsoPair.across hG ht hH hs hr1 hr2 e1 e2 hd hp hq
  have hdens := PinDense.density hG ht ⟨_,hr1,fun x => (e1 x).mpr⟩ hp
  have hpK (x) (hx:x∈D) (s:k) (hs':s∈K) :
      (∀ i j, (U x s).val.val i j ∈ K) ∧ (∀ i j, (V x s).val.val i j ∈ K) := by
    have hu := pos K hKG hG ht (hp x hx).pos (hp x hx).data.start (ha x hx).2
    exact ⟨hu s hs',neg K ht (hp x hx) hu s hs'⟩
  have hqK (x) (hx:x∈D) (s:k) (hs':s∈K) :
      (∀ i j, (Y x s).val.val i j ∈ K) ∧ (∀ i j, (Z x s).val.val i j ∈ K) := by
    have hu := pos K hKH hH hs (hq x hx).pos (hq x hx).data.start (hb x hx).2
    exact ⟨hu s hs',neg K hs (hq x hx) hu s hs'⟩
  obtain ⟨Q,hQ,hQ'⟩ := genOver ht hs hp hq hpK hqK hP hT hU hV hdens
  refine ⟨rigidity (fun x hx => (ha x hx).1) ?_,e,⟨(fun x t => hT t x),P,hP,?_⟩,
    fun i => ⟨Q i,hQ i,fun x => hQ' x i⟩⟩
  · exact ⟨U,V,fun x => PinFlag.coroot T (d x),fun x hx => (hp x hx).data,hdens⟩
  · intro x hx
    exact jet_curve (hp x hx).data.pos.zero (hp x hx).data.start (hq x hx).data.start P
      (fun s i => by rw [hP,hU x hx])

lemma sep_family (K:Subfield k) (hG : Model G w R) (h : Xr r)
    (hKG : ∀ f : MP k n, (∀ x ∈ G, eval (point x) f = 0) →
      f ∈ Ideal.span {f : MP k n | (∀ x ∈ G, eval (point x) f = 0) ∧ ∀ d, f.coeff d ∈ K}) :
    ∃ p : Xr r → Sq k n, ∀ x ∈ (PinHeight.chosen R h).image Prod.fst,
      pinning G w x (p x) ∧ ∀ i j, p x i j ∈ K := by
  classical
  have pick (x : Xr r) : ∃ t : Sq k n, x ∈ (PinHeight.chosen R h).image Prod.fst →
      pinning G w x t ∧ ∀ i j, t i j ∈ K := by
    by_cases hx : x ∈ (PinHeight.chosen R h).image Prod.fst
    · obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      simp only [PinHeight.chosen,Finset.mem_filter] at hu
      obtain ⟨t,ht⟩ := sepPin K hKG (((hG.2.2.2.2.2.2 i j).mp hu.1.1).1.2)
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h' => (hx h').elim⟩
  choose p hp using pick
  exact ⟨p,hp⟩

lemma sepIso [IsAlgClosed k] (K:Subfield k) [Infinite K]
    (hG : Model G w R) (hH : Model H v R)
    (h : Xr r) (hr : ∀ x ∈ R, PinCheck.dot x.1 h ≠ 0)
    (hKG : ∀ f : MP k n, (∀ x ∈ G, eval (point x) f = 0) →
      f ∈ Ideal.span {f : MP k n | (∀ x ∈ G, eval (point x) f = 0) ∧ ∀ d, f.coeff d ∈ K})
    (hKH : ∀ f : MP k m, (∀ x ∈ H, eval (point x) f = 0) →
      f ∈ Ideal.span {f : MP k m | (∀ x ∈ H, eval (point x) f = 0) ∧ ∀ d, f.coeff d ∈ K}) :
    ∃ e : G ≃* H, (∀ x : G, ∀ t : Fin r → kˣ, x.val.val = tor w t → (e x).val.val = tor v t)
      ∧ PolyK K e ∧ PolyK K e.symm := by
  obtain ⟨p,hp⟩ := sep_family K hG h hKG
  obtain ⟨q,hq⟩ := sep_family K hH h hKH
  obtain ⟨rg,f,hf,hfk⟩ := oneWay K hG hH h hr hKG hKH hp hq
  obtain ⟨rh,g,hg,hgk⟩ := oneWay K hH hG h hr hKH hKG hq hp
  let e : G ≃* H := { f with invFun := g, left_inv := TwoPins.inverse rg hf hg, right_inv := TwoPins.inverse rh hg hf }
  exact ⟨e,hf.1,hfk,hgk⟩

end
end RootOver

namespace RootOver
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle
variable {k:Type} [Field k] {n m r l:ℕ} {K:Subfield k} {G:Subgroup (Sq k n)ˣ}
  {H:Subgroup (Sq k m)ˣ} {J:Subgroup (Sq k l)ˣ}

lemma PolyK.comp {e:G→H} {f:H→J} (hf:PolyK K f) (he:PolyK K e) :
    PolyK K (fun x => f (e x)) := by
  intro i
  obtain ⟨Q,hQ,hqi⟩ := hf i
  choose P hP hp using he
  obtain ⟨q,rfl⟩ := coeff_from K Q hQ
  choose p h using fun j => coeff_from K (P j) (hP j)
  refine ⟨MvPolynomial.map K.subtype (bind₁ p q),?_,?_⟩
  · intro d
    rw [coeff_map]
    exact Subtype.property _
  intro x
  rw [map_bind₁,eval_bind]
  simp_rw [h,hp]
  exact hqi (e x)

lemma PolyK.conj {L:Subgroup (Sq k n)ˣ} {e:G → L} (c:(Sq k n)ˣ)
    (hc:∀ i j,c.val i j ∈ K) (he:∀ x,(e x).val = c*x.val*c⁻¹) : PolyK K e := by
  have hi := (raw_iff _ _).mp ((rawGroup K n).inv_mem ((raw_iff _ _).mpr hc))
  rintro ⟨b,i,j⟩
  let Q : MP K n := ∑ t:Fin n, (∑ u:Fin n,
      C (⟨_,hc i u⟩ : K) * X (b,u,t)) * C (⟨_,hi t j⟩:K)
  refine ⟨MvPolynomial.map K.subtype Q,?_,?_⟩
  · intro d
    rw [coeff_map]
    exact Subtype.property _
  intro x
  rw [he]
  cases b <;> simp [Q,point,Matrix.mul_apply,mul_assoc,
    Finset.mul_sum,Finset.sum_mul]
  all_goals apply Finset.sum_comm

def rebase (G:Subgroup (Sq k n)ˣ) (c:(Sq k n)ˣ) :
    G ≃* G.map (MulAut.conj c).toMonoidHom :=
  G.equivMapOfInjective _ (MulAut.conj c).injective

lemma rebase_val (c:(Sq k n)ˣ) (x:G) : (rebase G c x).val = c*x.val*c⁻¹ := rfl

lemma sepRebase (c:(Sq k n)ˣ) (hc:∀ i j,c.val i j ∈ K) :
    PolyK K (rebase G c) ∧ PolyK K (rebase G c).symm := by
  refine ⟨PolyK.conj c hc (rebase_val _),PolyK.conj c⁻¹ ?_ ?_⟩
  · exact (raw_iff _ _).mp ((rawGroup K n).inv_mem ((raw_iff _ _).mpr hc))
  intro x
  obtain ⟨y,rfl⟩ := (rebase G c).surjective x
  rw [MulEquiv.symm_apply_apply,rebase_val]
  group

lemma markIso [IsAlgClosed k] (K:Subfield k) [Infinite K] (c:(Sq k n)ˣ)
    (hc:∀ i j,c.val i j ∈ K)
    {R:Finset (Xr r × Xr r)} {w:Fin n → Xr r} {v:Fin m → Xr r}
    (hG : Model (G.map (MulAut.conj c).toMonoidHom) w R) (hH : Model H v R)
    (h : Xr r) (hr : ∀ x ∈ R, PinCheck.dot x.1 h ≠ 0)
    (hKG : ∀ f : MP k n, (∀ x ∈ G.map (MulAut.conj c).toMonoidHom, eval (point x) f = 0) →
      f ∈ Ideal.span {f : MP k n | (∀ x ∈ G.map (MulAut.conj c).toMonoidHom, eval (point x) f = 0) ∧ ∀ d, f.coeff d ∈ K})
    (hKH : ∀ f : MP k m, (∀ x ∈ H, eval (point x) f = 0) →
      f ∈ Ideal.span {f : MP k m | (∀ x ∈ H, eval (point x) f = 0) ∧ ∀ d, f.coeff d ∈ K}) :
    ∃ e : G ≃* H, (∀ x : G, ∀ t : Fin r → kˣ, (c*x.val*c⁻¹).val = tor w t → (e x).val.val = tor v t)
      ∧ PolyK K e ∧ PolyK K e.symm := by
  obtain ⟨e,he,hf,hg⟩ := sepIso K hG hH h hr hKG hKH
  obtain ⟨hc₁,hc₂⟩ := sepRebase (G:=G) c hc
  exact ⟨(rebase G c).trans e,fun x => he (rebase G c x),hf.comp hc₁,hc₂.comp hg⟩


lemma PolyK.eval_mem {e:G→H} (he:PolyK K e) (x:G)
    (hx:∀ i j,x.val.val i j∈K) : ∀ i j,(e x).val.val i j∈K := by
  intro i j
  obtain ⟨f,hf,hv⟩ := he (true,i,j)
  change point (e x).val (true,i,j) ∈ K
  rw [← hv,eval_eq]
  apply K.sum_mem
  intro d _
  apply K.mul_mem (hf d)
  exact K.prod_mem (fun a _ => K.pow_mem (raw_pt ((raw_iff _ _).mpr hx) a) _)

end
end RootOver

namespace RootOver
noncomputable section
open Orbit4
variable {F:Type} [Field F] {n m:ℕ}

lemma finishTw {H:Subgroup (Sq (AlgebraicClosure F) m)ˣ} {G:Subgroup (Sq (AlgebraicClosure F) n)ˣ}
    (e:H≃*G)
    (he:PolyK (separableClosure F (AlgebraicClosure F)).toSubfield e)
    (hi:PolyK (separableClosure F (AlgebraicClosure F)).toSubfield e.symm)
    (tw : ((AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F)) → Sq (AlgebraicClosure F) n → Sq (AlgebraicClosure F) n)
    (ht:∀ g : (AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F), ∀ x:H, ∃ y:H,
      (∀ i j, y.val.val i j = g (x.val.val i j)) ∧ (e y).val.val = tw g (e x).val.val) :
    (∀ g x, x∈G → (∀ i j,IsSeparable F (x.val i j)) → ∀ i j,IsSeparable F (tw g x.val i j)) ∧
    (∀ g k x, x∈G → tw (g*k) x.val=tw g (tw k x.val)) := by
  constructor
  · intro g x hx hs
    let t : G := ⟨x,hx⟩
    have hy : ∀ i j, IsSeparable F ((e.symm t).val.val i j) := hi.eval_mem t hs
    obtain ⟨y,hy',h⟩ := ht g (e.symm t)
    rw [e.apply_symm_apply] at h
    change ∀ i j, IsSeparable F (tw g t.val.val i j)
    rw [← h]
    apply he.eval_mem
    intro i j
    rw [hy']
    exact (hy i j).map g.toAlgHom g.injective
  intro g k x hx
  let t : G := ⟨x,hx⟩
  obtain ⟨y,hy,ey⟩ := ht k (e.symm t)
  obtain ⟨z,hz,ez⟩ := ht g y
  obtain ⟨u,hu,eu⟩ := ht (g*k) (e.symm t)
  have hzu : z = u := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [hz,hy,hu]
    rfl
  rw [e.apply_symm_apply] at ey eu
  change tw (g*k) t.val.val = tw g (tw k t.val.val)
  rw [← ey,← ez,← eu,hzu]

end
end RootOver

noncomputable section
namespace RootOver
open MvPolynomial Orbit4 PinnedJet
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {a : Xr r}

lemma span_reduce (K : Subfield k)
    (shrink : ∀ (f : MP k n), (∀ x ∈ G, eval (point x) f = 0) →
      ∀ i, f.coeff i = 1 → ∃ q : MP k n, (∀ x ∈ G, eval (point x) q = 0) ∧
        (∀ d, q.coeff d ∈ K) ∧ (∀ d, f.coeff d = 0 → q.coeff d = 0) ∧ q.coeff i = 1) :
    ∀ f : MP k n, (∀ x ∈ G, eval (point x) f = 0) →
      f ∈ Ideal.span {q : MP k n | (∀ x ∈ G, eval (point x) q = 0) ∧ ∀ d, q.coeff d ∈ K} := by
  classical
  intro f hf
  let J := Ideal.span {q : MP k n | (∀ x ∈ G, eval (point x) q = 0) ∧ ∀ d, q.coeff d ∈ K}
  change f ∈ J
  induction h : f.support.card using Nat.strong_induction_on generalizing f with
  | ind l ih =>
    by_cases h0 : f.support.Nonempty
    · obtain ⟨i,hi⟩ := h0
      have hn := mem_support_iff.mp hi
      let c := f.coeff i
      let g := C c⁻¹ * f
      have hg : ∀ x ∈ G, eval (point x) g = 0 := by
        intro x hx
        unfold g
        rw [map_mul,hf x hx,mul_zero]
      have hgi : g.coeff i = 1 := by
        unfold g
        rw [coeff_C_mul]
        exact inv_mul_cancel₀ hn
      obtain ⟨q,hq,hK,hsub,hqi⟩ := shrink g hg i hgi
      let d := f - C c * q
      have hd : ∀ x ∈ G, eval (point x) d = 0 := by
        intro x hx
        simp [d,hf x hx,hq x hx]
      have ds : d.support ⊆ f.support.erase i := by
        intro j hj
        have hne := mem_support_iff.mp hj
        simp only [d,coeff_sub,coeff_C_mul] at hne
        refine Finset.mem_erase.mpr ⟨?_,mem_support_iff.mpr ?_⟩
        · rintro rfl
          exact hne (by rw [hqi,mul_one,sub_self])
        · intro e
          have ez := hsub j (by simp [g,coeff_C_mul,e])
          exact hne (by rw [e,ez,mul_zero,sub_zero])
      have hl : d.support.card < l := h ▸ lt_of_le_of_lt (Finset.card_le_card ds)
        (Finset.card_erase_lt_of_mem hi)
      have hdJ := ih _ hl d hd rfl
      have hJ : C c * q ∈ J := Ideal.mul_mem_left J _ (Ideal.subset_span ⟨hq,hK⟩)
      simpa only [d,sub_add_cancel] using J.add_mem hdJ hJ
    · have he : f = 0 := by
        ext j
        change f.coeff j = 0
        exact Classical.byContradiction fun hne => h0 ⟨j,mem_support_iff.mpr hne⟩
      rw [he]
      exact J.zero_mem
end RootOver
end

noncomputable section
namespace RootOver
open MvPolynomial Orbit4 PinnedJet
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {a : Xr r}

open Filter
lemma eventual_sep (F : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (x : k) :
    ∀ᶠ l in atTop, iterateFrobenius k p l x ∈ separableClosure F k := by
  have : CharP (separableClosure F k) p :=
    (algebraMap (separableClosure F k) k).charP (algebraMap (separableClosure F k) k).injective p
  obtain ⟨s,a,ha⟩ := IsPurelyInseparable.pow_mem (separableClosure F k) p x
  filter_upwards [eventually_ge_atTop s] with l hl
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hx : x ^ (p^s) ∈ separableClosure F k := ha ▸ a.property
  rw [iterateFrobenius_def,pow_add,pow_mul]
  exact pow_mem hx _

lemma span_int (F : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hG : PinnedJet.integral G) :
    let K := (separableClosure F k).toSubfield
    ∀ f : MP k n, (∀ x ∈ G, eval (point x) f = 0) →
      f ∈ Ideal.span {q : MP k n | (∀ x ∈ G, eval (point x) q = 0) ∧ ∀ d, q.coeff d ∈ K} := by
  apply span_reduce
  intro f hf i hi
  obtain ⟨l,hl⟩ := ((eventually_all_finset f.support).mpr
    (fun j _ => eventual_sep F p (f.coeff j))).exists
  let τ := iterateFrobeniusEquiv k p l
  refine ⟨MvPolynomial.map τ.toRingHom f,?_,?_,?_,?_⟩
  · intro x hx
    have y := PinnedJet.unit_mem hG τ.symm hx
    have eq := PinnedJet.map_values τ (point (PinnedJet.mapUnit τ.symm x)) f
    rw [hf _ y,map_zero,PinnedJet.unit_coord] at eq
    have he : τ ∘ (τ.symm ∘ point x) = point x := funext fun j => τ.apply_symm_apply _
    rw [he] at eq
    exact eq
  · intro d
    rw [coeff_map]
    by_cases hd : f.coeff d = 0
    · rw [hd,map_zero]
      exact zero_mem _
    exact hl d (mem_support_iff.mpr hd)
  · intro j hj
    rw [coeff_map,hj,map_zero]
  · rw [coeff_map,hi,map_one]
end RootOver
end

noncomputable section
namespace RootOver
open MvPolynomial Orbit4 PinnedJet
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {a : Xr r}

lemma span_dense (K : Subfield k)
    (hd : ∀ q : MP k n, (∀ x ∈ G, (∀ j, point x j ∈ K) → eval (point x) q = 0) →
      ∀ x ∈ G, eval (point x) q = 0) :
    ∀ f : MP k n, (∀ x ∈ G, eval (point x) f = 0) →
      f ∈ Ideal.span {q : MP k n | (∀ x ∈ G, eval (point x) q = 0) ∧ ∀ d, q.coeff d ∈ K} := by
  classical
  apply span_reduce
  intro P hP i hi
  let e := Algebra.linearMap K k
  obtain ⟨π,hπ⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K k).injective)
  let R : MP K n := ∑ d ∈ P.support, monomial d (π (P.coeff d))
  have hr (d : Idx n →₀ ℕ) : R.coeff d = π (P.coeff d) := by
    by_cases hd : d ∈ P.support
    · simp [R,coeff_monomial,hd]
    have e : P.coeff d = 0 := Classical.byContradiction fun he => hd (mem_support_iff.mpr he)
    simp [R,coeff_monomial,hd,e]
  refine ⟨MvPolynomial.map K.subtype R,hd _ ?_,fun j => ?_,fun j hj => ?_,?_⟩
  · intro x hx hK
    have he : eval (point x) (MvPolynomial.map K.subtype R) =
        K.subtype (π (eval (point x) P)) := by
      rw [eval_eq (point x) P]
      simp only [R,map_sum,map_monomial,eval_monomial,Finsupp.prod]
      apply Finset.sum_congr rfl
      intro d _
      let u : K := ⟨∏ j ∈ d.support, point x j ^ d j,
        K.prod_mem (fun j _ => K.pow_mem (hK j) _)⟩
      have h : π (P.coeff d * u.val) = u * π (P.coeff d) := by
        rw [mul_comm]
        exact π.map_smul u _
      change (π (P.coeff d) : k) * u.val = ((π (P.coeff d * u.val) : K) : k)
      rw [h]
      exact mul_comm _ _
    rw [he,hP x hx,map_zero,map_zero]
  · rw [coeff_map]
    exact (R.coeff j).property
  · rw [coeff_map,hr,hj,map_zero,map_zero]
  · rw [coeff_map,hr,hi]
    exact congrArg Subtype.val (DFunLike.congr_fun hπ (1:K))
end RootOver
end

noncomputable section
namespace RootOver
open MvPolynomial Orbit4 PinnedJet
variable {F : Type} [Field F] [Infinite F] {n : ℕ}

lemma span_left (p : ℕ) [Fact p.Prime] [CharP F p]
    (H : Subgroup (Sq (AlgebraicClosure F) n)ˣ)
    (hcl : ∀ x : (Sq (AlgebraicClosure F) n)ˣ, (∀ f, (∀ y ∈ H, eval (point y) f = 0) → eval (point x) f = 0) → x ∈ H)
    (hirr : ∀ f g, SatakeData.vanish H (f*g) → SatakeData.vanish H f ∨ SatakeData.vanish H g)
    (hrat : ∀ f, SatakeData.vanish H f → f ∈ Ideal.span {q | SatakeData.vanish H q ∧
      ∃ a : MP F n, MvPolynomial.map (algebraMap F (AlgebraicClosure F)) a = q})
    (c : (Sq (AlgebraicClosure F) n)ˣ) (hc : ∀ i j, IsSeparable F (c.val i j)) :
    let G := H.map (MulAut.conj c).toMonoidHom
    let K := (separableClosure F (AlgebraicClosure F)).toSubfield
    ∀ f : MP (AlgebraicClosure F) n, (∀ x ∈ G, eval (point x) f = 0) →
      f ∈ Ideal.span {q : MP (AlgebraicClosure F) n | (∀ x ∈ G, eval (point x) q = 0) ∧ ∀ d, q.coeff d ∈ K} := by
  intro G K
  apply span_dense
  intro q hv x hx
  obtain ⟨z,hz,rfl⟩ := hx
  let P := PinDense.left c (PinDense.right c⁻¹ q)
  have e (x : (Sq (AlgebraicClosure F) n)ˣ) : eval (point x) P = eval (point (c*x*c⁻¹)) q :=
    (PinDense.ev_left c x (PinDense.right c⁻¹ q)).trans (PinDense.ev_right c⁻¹ (c*x) q)
  change eval (point (c*z*c⁻¹)) q = 0
  rw [← e]
  by_contra h
  obtain ⟨y,hy,hn,hs⟩ := MarkPointSep.hit p H hcl hirr hrat P (fun hf => h (hf z hz))
  apply hn
  change eval (point y) P = 0
  rw [e]
  apply hv _ ⟨y,hy,rfl⟩
  have cs : RPar.sep F c.val := hc
  have ys : RPar.sep F y.val := hs
  have ci := cs.inv c.isUnit
  rw [← Matrix.coe_units_inv] at ci
  have hcy : RPar.sep F (c*y*c⁻¹).val := (cs.mul ys).mul ci
  have hcyi := hcy.inv (c*y*c⁻¹).isUnit
  rw [← Matrix.coe_units_inv] at hcyi
  rintro ⟨b,i,j⟩
  cases b
  · exact hcyi i j
  · exact hcy i j
end RootOver
end
