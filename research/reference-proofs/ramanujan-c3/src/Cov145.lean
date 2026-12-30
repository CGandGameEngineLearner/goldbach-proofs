import Curve145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

theorem cov (t : GLPoints n K) (x y : Matrix.GeneralLinearGroup (Fin n) A)
    (h : extendGL L t * up A x * (extendGL L t)⁻¹ = up A y) :
    t * down f x * t⁻¹ = down f y := by
  let i := Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap K A)
  have hd : down f (i t) = t := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact f.commutes (t.val a b)
  have hu : i t * x * (i t)⁻¹ = y := by
    apply up_inj
    rw [map_mul,map_mul,map_inv]
    exact h
  have e := congrArg (down f) hu
  rwa [map_mul,map_mul,map_inv,hd] at e

theorem weight (a : Weight r) (t : SplitPoints r K) :
    algebraMap K L (wtEval a t : K) =
      (wtEval a (change (algebraMap K L) t) : L) := by
  have e : Units.map (algebraMap K L).toMonoidHom (wtEval a t) =
      wtEval a (change (algebraMap K L) t) := by simp only [wtEval,change,map_prod,map_zpow]
  exact congrArg Units.val e

#print axioms cov
#print axioms weight

variable {H X : Subgroup (GLPoints n K)} {J Y : Subgroup (GLPoints n L)}
  (T : TorusChart r H) (U : TorusChart r J)

def Descends (X : Subgroup (GLPoints n K)) (Y : Subgroup (GLPoints n L)) : Prop :=
  ∀ (B : Subalgebra K L) (g : B →ₐ[K] K) (w : Matrix.GeneralLinearGroup (Fin n) B),
    up B w ∈ Y → down g w ∈ X

def Compatible : Prop := ∀ t, extendGL L (T.t t) = U.t (change (algebraMap K L) t)

theorem specialize_root (ht : Compatible T U) (hd : Descends X Y)
    {a : Weight r} {u : L → GLPoints n L} (hu : RootMap U Y a u)
    (w : K → Matrix.GeneralLinearGroup (Fin n) A)
    (hw : ∀ x, up A (w x) = u (algebraMap K L x))
    (P : Fin n → Fin n → Polynomial A) (hp : ∀ x i j,
      (w x).val i j = (P i j).eval (algebraMap K A x))
    (Q : MvPolynomial (Fin n × Fin n) A)
    (hq : ∀ x, MvPolynomial.eval (fun b => (u x).val b.1 b.2)
      (MvPolynomial.map A.val.toRingHom Q) = x) :
    RootMap T X a (fun x => down f (w x)) := by
  obtain ⟨ha,h0,hadd,hmem,_,_,hc⟩ := hu
  refine ⟨ha,?_,?_,fun x => hd A f _ (by rw [hw];exact hmem _),?_,?_,?_⟩
  · have he : w 0 = 1 := by apply up_inj;rw [hw,map_zero,h0,map_one]
    dsimp only
    rw [he,map_one]
  · intro x y
    have he : w (x+y) = w x * w y := by apply up_inj;rw [map_mul,hw,hw,hw,map_add,hadd]
    dsimp only
    rw [he,map_mul]
  · intro i j
    refine ⟨(P i j).map f.toRingHom,fun x => ?_⟩
    change f ((w x).val i j) = _
    rw [hp,forward_poly]
  · exact ⟨_,inverse_poly f Q w (fun x => by rw [hw];exact hq _)⟩
  intro t x
  apply cov
  rw [hw,hw,ht t,hc,map_mul,weight]

#print axioms specialize_root

theorem positive_down [IsAlgClosed K] (ht : Compatible T U) (hd : Descends X Y)
    (a : Weight r) (h : Positive U Y a) : Positive T X a := by
  obtain ⟨u,hu⟩ := h
  have ⟨_,h0,hadd,_,hpoly,⟨Q,hq⟩,_⟩ := hu
  choose P hp using hpoly
  obtain ⟨B,⟨g⟩,⟨p,hp'⟩,⟨q,hq'⟩⟩ := joint (K := K) P Q
  have hi (x : L) : (u x)⁻¹ = u (-x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hadd,add_neg_cancel,h0]
  obtain ⟨w,hw,he⟩ := curve u p hi (fun i j x => by rw [hp'];exact hp i j x)
  exact ⟨_,specialize_root g T U ht hd hu w hw p he q (by rw [hq'];exact hq)⟩

#print axioms positive_down
