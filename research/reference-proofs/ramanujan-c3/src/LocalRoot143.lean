import SimpleDag143
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

def SimpleAlignment : Prop :=
  ∀ (w : Ramanujan.Place F) (q : PlaceLift w)
    (S : StandardLevi (G.group.localPoints w) r) (_ : DualLeviAt C q S) (a b : Weight r),
    SimpleWeight S.torus S.G.borel.geom a → CorootOf S.torus a b →
      SimpleWeight D.target D.borel b

theorem dag_generators (align : SimpleAlignment C) (H : Square m) (h : FixedForm C H)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H)
    (P : GLPoints m ℂ) (hp : P.val = finalGram C H) (L : DualLeviAt C p R)
    (x : GLPoints m ℂ) (hx : x ∈ DualLeviGenerators R D) :
    dag P x ∈ DualLeviGenerators R D := by
  rcases hx with ⟨t,rfl⟩|⟨a,b,u,z,hs,hl,hc,hr,rfl⟩
  · rw [dag_eq P _ (D.target.t (barT t)) (by rw [hp];exact final_torus C H ht t)]
    exact Or.inl ⟨_,rfl⟩
  have hi : u (star 1) ∈ D.simpleGenerators :=
    Or.inr ⟨b,u,star 1,align v p R L a b hs hc,hr,rfl⟩
  have he := fixed_closed C H h ht P hp (Subgroup.subset_closure hi)
  refine Or.inr ⟨a,b,adjRoot P u,star z,hs,hl,hc,?_,by simp [adjRoot,dag]⟩
  rcases hr with hu|hu
  · exact Or.inr (adjRoot_map P hu (by rw [hp];exact final_rotations C H ht) he)
  have hn := adjRoot_map P hu (by rw [hp];exact final_rotations C H ht) he
  rw [neg_neg] at hn
  exact Or.inl hn

#print axioms dag_generators
