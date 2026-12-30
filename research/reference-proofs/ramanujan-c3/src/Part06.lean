import Part05

section SourceReadTruncated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem penultimate {A : Type} [MonoidWithZero A] {x : A} (hx : x ≠ 0)
    (hn : IsNilpotent x) : ∃ k : ℕ, x^(k+1) ≠ 0 ∧ x^(k+2) = 0 := by
  obtain ⟨n,hn⟩ := hn
  suffices ∀ j : ℕ, x^(j+1) = 0 → ∃ k : ℕ, x^(k+1) ≠ 0 ∧ x^(k+2) = 0 from
    this n (by rw [pow_succ,hn,zero_mul])
  intro j
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    intro e
    by_cases h : x^(j+1) = 0
    · exact ih h
    · exact ⟨j,h,e⟩

theorem read_truncated {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : Module.End ℂ V) (hd : D ≠ 0) (hn : IsNilpotent D) (n : ℕ) (h : 2 ≤ n) :
    ∃ (l : Module.Dual ℂ (Module.End ℂ V)) (a b : ℂ), ∀ z : ℂ,
      (l (truncated n D z) - a) * b = z := by
  obtain ⟨k,hk,he⟩ := penultimate hd hn
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp hk)
  let f : Module.Dual ℂ (Module.End ℂ V) := l.comp (LinearMap.mulRight ℂ (D^k))
  refine ⟨f,l (D^k),(l (D^(k+1)))⁻¹,?_⟩
  intro z
  change (l (truncated n D z * D^k) - _) * _ = _
  rw [exponential_top_term D z n k h he,map_add,map_smul,add_sub_cancel_left,
    smul_eq_mul,mul_assoc,mul_inv_cancel₀ hl,mul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReadTruncated


section SourceExpPolynomialRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem exp_lin (Y : Square m) (z : ℂ) : lin (expMatrix Y z).val = expLine (lin Y) z := by
  exact congrArg Units.val ((asGL m).apply_symm_apply (exponentialUnit (lin Y) z))

theorem exp_polynomial (h : IsNilpotent Y) (i j : Fin m) :
    ∃ p : Polynomial ℂ, ∀ z, (expMatrix Y z).val i j = p.eval z := by
  obtain ⟨n,hn⟩ := h.map (Matrix.toLinAlgEquiv' (R := ℂ))
  let l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ)) :=
    (deltaSlot (true,i,j)).comp Matrix.toLinAlgEquiv'.symm.toLinearMap
  obtain ⟨p,hp⟩ := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _
    (lin Y) (n+2) (by omega) l).1
  refine ⟨p,?_⟩
  intro z
  have e : l (lin (expMatrix Y z).val) = (expMatrix Y z).val i j := by
    change (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' _)) i j = _
    rw [AlgEquiv.symm_apply_apply]
  rw [← e,exp_lin,exp_truncated _ (n+2) (pow_eq_zero_of_le (by omega) hn)]
  exact hp z

theorem exp_inverse_polynomial (hy : Y ≠ 0) (h : IsNilpotent Y) :
    ∃ q : MvPolynomial (Fin m × Fin m) ℂ, ∀ z,
      eval (fun i => (expMatrix Y z).val i.1 i.2) q = z := by
  have e : lin Y ≠ 0 := (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr hy
  have k : IsNilpotent (lin Y) := h.map Matrix.toLinAlgEquiv'
  obtain ⟨n,hn⟩ := k
  obtain ⟨l,a,b,hl⟩ := read_truncated _ e ⟨n,hn⟩ (n+2) (by omega)
  refine ⟨(rename Prod.snd (testSlot l) - C a) * C b,?_⟩
  intro z
  rw [map_mul,map_sub,eval_C,eval_C,eval_rename,eval_testSlot]
  change (l (lin (expMatrix Y z).val) - a) * b = z
  rw [exp_lin,exp_truncated _ (n+2) (pow_eq_zero_of_le (by omega) hn)]
  exact hl z

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpPolynomialRoot


section SourceExpConjugate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem exp_conjugate (h : IsNilpotent Y) (g : GLPoints m ℂ)
    (c : ℂ) (hc : actMatrix g Y = c • Y) (z : ℂ) :
    g * expMatrix Y z * g⁻¹ = expMatrix Y (c*z) := by
  have e : conjMap (asGL m g) (lin Y) = c • lin Y := by
    unfold actMatrix at hc
    have k := congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) hc
    rw [map_mul,map_mul,map_smul] at k
    exact k
  obtain ⟨n,hn⟩ := h.map (Matrix.toLinAlgEquiv' (R := ℂ))
  apply (asGL m).injective
  rw [map_mul,map_mul,map_inv]
  apply Units.ext
  change conjMap (asGL m g) (lin (expMatrix Y z).val) = lin (expMatrix Y (c*z)).val
  rw [exp_lin,exp_lin,exp_truncated _ n hn,exp_truncated _ n hn,conjugate_truncated,e]
  unfold truncated
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow,smul_smul,mul_pow]
  congr 1
  ring

theorem exp_velocity (Y : Square m) : velocity (expMatrix Y) = Y := by
  have k := expMatrix_deriv Y
  change HasDerivAt (fun z i j => (expMatrix Y z).val i j) (fun i j => Y i j) 0 at k
  ext i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp k i) j).deriv

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpConjugate


section SourceWeightRootMap
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem nonzero_weight_root (hy : Y ∈ lieSpace (neutral B)) (hne : Y ≠ 0)
    (b : Weight r) (hb : b ≠ 0)
    (he : ∀ t, actMatrix (T.t t) Y = (wtEval b t : ℂ) • Y) :
    RootMap T (neutral B) b (expMatrix Y) := by
  have hn : IsNilpotent Y := by
    obtain ⟨t,e⟩ := weight_onto hb (Units.mk0 (1/2 : ℂ) (by norm_num))
    have k := he t
    rw [e,Units.val_mk0] at k
    exact scaledNilpotent (T.t t) Y (1/2) (by norm_num) (by norm_num) k
  refine ⟨hb,?_,?_,?_,exp_polynomial hn,exp_inverse_polynomial hne hn,
    fun t => exp_conjugate hn _ _ (he t)⟩
  · have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
    rw [expMatrix,e,map_one]
  · intro x y
    unfold expMatrix
    rw [← map_mul]
    exact congrArg (asGL m).symm (Units.ext (expLine_add (lin Y) x y))
  · intro z
    change asGL m (expMatrix Y z) ∈ B.J
    rw [expMatrix,MulEquiv.apply_symm_apply]
    exact exponential_mem B.closed (lie_tangent hy) z

def allRootVelocities (T : TorusChart r (neutral B)) : Set (Square m) :=
  {Y | ∃ (a : Weight r) (u : ℂ → GLPoints m ℂ),
    RootMap T (neutral B) a u ∧ velocity u = Y}

theorem root_velocity_lie : Submodule.span ℂ (allRootVelocities T) ≤ lieSpace (neutral B) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,u,h,rfl⟩
  simpa using conjugate_root _ h (neutral B) h.2.2.2.1 1 (neutral B).one_mem

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWeightRootMap


section SourceRootSpaceDecomposition
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem root_space_decomposition (T : TorusChart r (neutral B)) :
    lieSpace (neutral B) = lieSpace T.t.range ⊔ Submodule.span ℂ (allRootVelocities T) := by
  apply le_antisymm _ (sup_le (lie_mono _ _ T.inside) root_velocity_lie)
  intro Y hy
  let A := orbitExpansion T Y
  rw [A.total]
  apply Submodule.sum_mem
  intro b hb
  by_cases e : b = 0
  · apply Submodule.mem_sup_left
    apply zero_weight_lie (A.in_lie hy b hb)
    intro t
    rw [A.eigen t b hb]
    simp [e,wtEval]
  by_cases hz : A.coeff b = 0
  · rw [hz]
    exact Submodule.zero_mem _
  apply Submodule.mem_sup_right
  apply Submodule.subset_span
  exact ⟨b,_,nonzero_weight_root (A.in_lie hy b hb) hz b e (fun t => A.eigen t b hb),
    exp_velocity _⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootSpaceDecomposition


section SourceOtherRootDirections
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def OtherRootDirections (D : BasedDual G B r) : Prop :=
  ∀ (b : Weight r), ¬ SimpleWeight D.target D.borel b →
    ¬ SimpleWeight D.target D.borel (-b) →
    ∀ (u : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) b u →
      velocity u ∈ lieSpace (wordSubgroup D)

theorem OtherRootDirections.generates (h : OtherRootDirections D) :
    neutral B ≤ Subgroup.closure D.simpleGenerators := by
  apply subgroup_of_lie (neutral B) (wordSubgroup D) D.red.1 D.red.2.1 (word_closed D) (simple_inside D)
  rw [root_space_decomposition D.target]
  apply sup_le
  · exact lie_mono _ _ (fun x hx => Subgroup.subset_closure (Or.inl hx))
  apply Submodule.span_le.mpr
  rintro _ ⟨b,u,hu,rfl⟩
  by_cases he : SimpleWeight D.target D.borel b ∨ SimpleWeight D.target D.borel (-b)
  · have k : ∀ z, u z ∈ wordSubgroup D := by
      intro z
      apply Subgroup.subset_closure
      right
      rcases he with hp|hn
      · exact ⟨b,u,z,hp,Or.inl hu,rfl⟩
      · exact ⟨-b,u,z,hn,Or.inr (by rwa [neg_neg]),rfl⟩
    simpa using conjugate_root _ hu (wordSubgroup D) k 1 (wordSubgroup D).one_mem
  exact h b (fun e => he (Or.inl e)) (fun e => he (Or.inr e)) u hu

theorem other_root_iff (D : BasedDual G B r) :
    OtherRootDirections D ↔ neutral B ≤ Subgroup.closure D.simpleGenerators := by
  refine ⟨fun h => h.generates,?_⟩
  intro h b _ _ u hu
  exact lie_mono (wordSubgroup D) (neutral B) h
    (root_velocity_lie (T := D.target) (Submodule.subset_span ⟨b,u,hu,rfl⟩))

def otherPin (C : PinnedAction D) (h : OtherRootDirections D) (hm : ∃ V, MetricExists C V) :
    CompactPin C := generatedPin C h.generates hm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOtherRootDirections


section SourceMovesWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def MovesWeight (D : BasedDual G B r) (b c : Weight r) :=
  ∃ g ∈ wordSubgroup D, ∀ t, ∃ s,
    g * D.target.t t * g⁻¹ = D.target.t s ∧ wtEval b s = wtEval c t

theorem MovesWeight.trans {a b c : Weight r} (h : MovesWeight D a b) (k : MovesWeight D b c) :
    MovesWeight D a c := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨u,hu,hk⟩ := k
  refine ⟨g*u,(wordSubgroup D).mul_mem hg hu,?_⟩
  intro t
  obtain ⟨s,es,hs⟩ := hk t
  obtain ⟨v,ev,hv⟩ := he s
  refine ⟨v,?_,hv.trans hs⟩
  rw [← ev,← es,_root_.mul_inv_rev]
  group

theorem move_root {u : ℂ → GLPoints m ℂ} {b c : Weight r}
    (hu : RootMap D.target (neutral B) b u) (hc : c ≠ 0) (h : MovesWeight D b c) :
    ∃ g ∈ wordSubgroup D, RootMap D.target (neutral B) c (reflectedLine g u) := by
  obtain ⟨g,hg,he⟩ := h
  have hj := simple_inside D hg
  refine ⟨g,hg,hc,?_,?_,?_,reflected_polynomial hu g,?_,?_⟩
  · simp [reflectedLine,hu.2.1]
  · intro x y
    unfold reflectedLine
    rw [hu.2.2.1]
    group
  · exact fun x => (neutral B).mul_mem ((neutral B).mul_mem ((neutral B).inv_mem hj)
      (hu.2.2.2.1 x)) hj
  · obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    refine ⟨MvPolynomial.bind₁ (readConjugate g⁻¹) p,?_⟩
    intro z
    rw [eval_conjugate,show (g⁻¹)⁻¹ * reflectedLine g u z * g⁻¹ = u z by
      unfold reflectedLine; group,hp]
  · intro t x
    obtain ⟨s,es,hs⟩ := he t
    unfold reflectedLine
    rw [← hs,← hu.2.2.2.2.2.2,← es]
    group

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMovesWeight


section SourceSimpleOrbitCover
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def SimpleOrbitCover (D : BasedDual G B r) : Prop :=
  ∀ b, Positive D.target (neutral B) b →
    ∃ i : SimpleIndex D, MovesWeight D b i.val ∨ MovesWeight D b (-i.val)

theorem SimpleOrbitCover.root_mem (h : SimpleOrbitCover D)
    {b : Weight r} {u : ℂ → GLPoints m ℂ} (hu : RootMap D.target (neutral B) b u)
    (z : ℂ) : u z ∈ wordSubgroup D := by
  obtain ⟨i,hi⟩ := h b ⟨u,hu⟩
  have hn : i.val ≠ 0 := i.property.1.choose_spec.1
  have k : ∃ g ∈ wordSubgroup D, reflectedLine g u z ∈ wordSubgroup D := by
    rcases hi with hp|hm
    · obtain ⟨g,hg,hv⟩ := move_root hu hn hp
      exact ⟨g,hg,Subgroup.subset_closure (Or.inr ⟨_,_,z,i.property,Or.inl hv,rfl⟩)⟩
    · obtain ⟨g,hg,hv⟩ := move_root hu (neg_ne_zero.mpr hn) hm
      exact ⟨g,hg,Subgroup.subset_closure (Or.inr ⟨_,_,z,i.property,Or.inr hv,rfl⟩)⟩
  obtain ⟨g,hg,hv⟩ := k
  have e := (wordSubgroup D).mul_mem ((wordSubgroup D).mul_mem hg hv) ((wordSubgroup D).inv_mem hg)
  rwa [show g * reflectedLine g u z * g⁻¹ = u z by unfold reflectedLine; group] at e

theorem SimpleOrbitCover.generates (h : SimpleOrbitCover D) :
    neutral B ≤ Subgroup.closure D.simpleGenerators := by
  apply OtherRootDirections.generates
  intro b _ _ u hu
  simpa using conjugate_root _ hu (wordSubgroup D) (h.root_mem hu) 1 (wordSubgroup D).one_mem

def orbitPin (C : PinnedAction D) (h : SimpleOrbitCover D) (hm : ∃ V, MetricExists C V) :
    CompactPin C := generatedPin C h.generates hm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSimpleOrbitCover


section SourceRootWeightDifference
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.block_witness (Y : Square m) (hn : Y ≠ 0) :
    ∃ a ∈ A.support, ∃ b ∈ A.support, A.coeff a * Y * A.coeff b ≠ 0 := by
  have e : (∑ a ∈ A.support, A.coeff a) = 1 := by
    ext i j
    rw [Matrix.sum_apply,A.total]
  by_contra! h
  apply hn
  calc
    Y = (∑ a ∈ A.support, A.coeff a) * Y * (∑ b ∈ A.support, A.coeff b) := by rw [e]; simp
    _ = 0 := by
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero (h a ha)

theorem TorusCoefficients.weight_diff (Y : Square m) (hn : Y ≠ 0)
    (c : Weight r) (h : ∀ t, actMatrix (T.t t) Y = (wtEval c t : ℂ) • Y) :
    ∃ a ∈ A.support, ∃ b ∈ A.support, c = a - b := by
  obtain ⟨a,ha,b,hb,hne⟩ := A.block_witness Y hn
  refine ⟨a,ha,b,hb,?_⟩
  apply eq_sub_iff_add_eq.mpr
  refine character_injective (r := r) ?_
  apply MonoidHom.ext
  intro t
  have e := congrArg (fun M : Square m => M * (T.t t).val) (h t)
  simp only [actMatrix,mul_assoc,Units.inv_mul,mul_one,smul_mul_assoc] at e
  have p : A.coeff a * (T.t t).val = (wtEval a t : ℂ) • A.coeff a := by
    ext i j
    exact (A.eigen t i j a ha).trans (mul_comm _ _)
  have q : (T.t t).val * A.coeff b = (wtEval b t : ℂ) • A.coeff b := by
    ext i j
    exact (A.left_eigen t i j b hb).trans (mul_comm _ _)
  have k := congrArg (fun M : Square m => A.coeff a * M * A.coeff b) e
  rw [← mul_assoc,p,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    mul_assoc (A.coeff a) Y,mul_assoc,mul_assoc Y,q,mul_smul_comm,mul_smul_comm,smul_smul,← mul_assoc] at k
  have w := (smul_left_injective ℂ hne) k.symm
  change (wtEval (c+b) t : ℂ) = (wtEval a t : ℂ)
  rw [show wtEval (c+b) t = wtEval c t * wtEval b t by
    simp only [wtEval,Pi.add_apply,_root_.zpow_add,Finset.prod_mul_distrib]]
  exact w

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootWeightDifference


section SourceRootDescent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def rootWeights (D : BasedDual G B r) := {b | Positive D.target (neutral B) b}

theorem finite_rootWeights (D : BasedDual G B r) : (rootWeights D).Finite := by
  let A := torusCoefficients D.target
  refine (Set.Finite.image (fun p : Weight r × Weight r => p.1 - p.2)
    (A.support.finite_toSet.prod A.support.finite_toSet)).subset ?_
  rintro b ⟨u,hu⟩
  obtain ⟨a,ha,c,hc,e⟩ := A.weight_diff (velocity u) (velocity_nonzero hu) b (velocity_weight hu)
  exact ⟨(a,c),⟨ha,hc⟩,e.symm⟩

theorem move_refl (D : BasedDual G B r) (b : Weight r) : MovesWeight D b b := by
  refine ⟨1,(wordSubgroup D).one_mem,fun t => ⟨t,by simp,rfl⟩⟩

def RootDescent (D : BasedDual G B r) (lt : Weight r → Weight r → Prop) : Prop :=
  ∀ b ∈ rootWeights D, ¬ SimpleWeight D.target D.borel b → ¬ SimpleWeight D.target D.borel (-b) →
    ∃ a ∈ rootWeights D, lt a b ∧ MovesWeight D b a

theorem orbit_of_descent (lt : Weight r → Weight r → Prop) [IsStrictOrder (Weight r) lt]
    (hd : RootDescent D lt) : SimpleOrbitCover D := by
  intro b hb
  let bad := {x ∈ rootWeights D | MovesWeight D b x}
  have hf : bad.Finite := (finite_rootWeights D).subset fun _ h => h.1
  have wf : WellFounded (Subrel lt (· ∈ bad)) := hf.wellFoundedOn
  obtain ⟨⟨x,hx,hm⟩,_,hmin⟩ := wf.has_min Set.univ ⟨⟨b,hb,move_refl D b⟩,Set.mem_univ _⟩
  by_cases h : SimpleWeight D.target D.borel x
  · exact ⟨⟨x,h⟩,Or.inl hm⟩
  by_cases k : SimpleWeight D.target D.borel (-x)
  · exact ⟨⟨-x,k⟩,Or.inr (by simpa using hm)⟩
  obtain ⟨a,ha,he,hg⟩ := hd x hx h k
  exact (hmin ⟨a,ha,hm.trans hg⟩ (Set.mem_univ _) he).elim

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootDescent


section SourceNormalizerRow
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

theorem TorusCoefficients.normalizer_row (A : TorusCoefficients T)
    (g : GLPoints m ℂ) (q : SplitPoints r ℂ → SplitPoints r ℂ)
    (h : ∀ t, g * T.t t * g⁻¹ = T.t (q t))
    (a : Weight r) (ha : a ∈ A.support) (hn : A.coeff a ≠ 0) :
    ∃ b : ↥A.support, ∀ t, wtEval a (q t) = wtEval b.val t := by
  have hex : ∃ b ∈ A.support, A.coeff a * g.val * A.coeff b ≠ 0 := by
    by_contra! he
    have e : (∑ b ∈ A.support, A.coeff b) = 1 := by
      ext i j
      rw [Matrix.sum_apply,A.total]
    have z := Finset.sum_eq_zero he
    rw [← Finset.mul_sum,e,mul_one] at z
    apply hn
    simpa [mul_assoc] using congrArg (fun M : Square m => M * g.inv) z
  obtain ⟨b,hb,hnz⟩ := hex
  refine ⟨⟨b,hb⟩,fun t => Units.ext ?_⟩
  have e : (T.t (q t)).val * g.val = g.val * (T.t t).val := by
    rw [← h]; simp [mul_assoc]
  have p : A.coeff a * (T.t (q t)).val = (wtEval a (q t) : ℂ) • A.coeff a := by
    ext i j
    exact (A.eigen (q t) i j a ha).trans (mul_comm _ _)
  have u : (T.t t).val * A.coeff b = (wtEval b t : ℂ) • A.coeff b := by
    ext i j
    exact (A.left_eigen t i j b hb).trans (mul_comm _ _)
  have k := congrArg (fun M : Square m => A.coeff a * M * A.coeff b) e
  rw [← mul_assoc,p,smul_mul_assoc,smul_mul_assoc,← mul_assoc (A.coeff a) g.val,
    mul_assoc (A.coeff a * g.val),u,mul_smul_comm] at k
  exact (smul_left_injective ℂ hnz) k

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNormalizerRow


section SourceNormalizerShear
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

theorem split_divisible (d : ℕ) (hd : 0 < d) (t : SplitPoints r ℂ) :
    ∃ s : SplitPoints r ℂ, s ^ d = t := by
  choose s hs using fun i => unit_power (d : ℤ) (by omega) (t i)
  exact ⟨s,funext fun i => by simpa using hs i⟩

theorem normalizer_shear (g : GLPoints m ℂ) (δ : SplitPoints r ℂ →* SplitPoints r ℂ)
    (hz : ∀ t, δ (δ t) = 1) (h : ∀ t, g * T.t t * g⁻¹ = T.t (t * δ t)) :
    ∀ t, δ t = 1 := by
  let A := torusCoefficients T
  have hp (n : ℕ) (t : SplitPoints r ℂ) :
      g^n * T.t t * (g^n)⁻¹ = T.t (t * δ t ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',_root_.mul_inv_rev,mul_assoc g,← mul_assoc (g * _),mul_assoc g,ih,h,
        map_mul δ,map_pow δ,hz,one_pow,mul_one,mul_assoc,← pow_succ]
  intro t
  apply T.injective
  rw [map_one,← map_one T.t]
  apply Units.ext
  ext i j
  rw [A.expand,A.expand]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hn : A.coeff a = 0
  · simp [hn]
  choose b hb using fun n => A.normalizer_row _ _ (hp n) a ha hn
  obtain ⟨u,v,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite b
  suffices aux : ∀ x y : ℕ, x < y → b x = b y →
      weightCharacter ℂ a (δ t) = weightCharacter ℂ a 1 by
    rcases lt_or_gt_of_ne hne with hl|hl
    · rw [aux u v hl he]
    rw [aux v u hl he.symm]
  intro x y hl e
  obtain ⟨s,hs⟩ := split_divisible (y-x) (by omega) t
  have k := (hb x s).trans (by rw [e]; exact (hb y s).symm :
    wtEval (b x).val s = wtEval a (s * δ s ^ y))
  have l : weightCharacter ℂ a (s * δ s ^ x) = weightCharacter ℂ a (s * δ s ^ y) :=
    congrArg Units.val k
  rw [show y = x + (y-x) by omega, pow_add,← mul_assoc,map_mul _ (s * _)] at l
  have hnz : weightCharacter ℂ a (s * δ s ^ x) ≠ 0 := (wtEval a (s * δ s ^ x)).ne_zero
  rw [← hs,map_pow δ,map_one]
  exact mul_left_cancel₀ hnz (l.symm.trans (mul_one _).symm)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNormalizerShear


section SourceReflectionUnique
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

theorem normalizer_unique (g : GLPoints m ℂ) (q : SplitPoints r ℂ → SplitPoints r ℂ)
    (h : ∀ t, g * T.t t * g⁻¹ = T.t (q t)) (b : Weight r)
    (hw : ∀ t, wtEval b (q t) = wtEval b t)
    (hk : ∀ t, wtEval b t = 1 → q t = t) : ∀ t, q t = t := by
  let Q : SplitPoints r ℂ →* SplitPoints r ℂ := {
    toFun := q
    map_one' := hk 1 (by simp [wtEval])
    map_mul' := fun x y => T.injective (by rw [map_mul,← h,← h,← h,map_mul]; group) }
  let δ := Q / MonoidHom.id _
  have he (t) : δ t = q t / t := rfl
  have hz (t) : δ (δ t) = 1 := by
    rw [he,hk,div_self']
    rw [he,show wtEval b (q t / t) = wtEval b (q t) / wtEval b t by
      simp [wtEval,div_zpow,Finset.prod_div_distrib],hw,div_self']
  intro t
  apply div_eq_one.mp
  exact normalizer_shear (T := T) g δ hz (fun s => by rw [h,he,mul_div_cancel ] ) t

theorem reflection_unique {a b : Weight r} (hc : CorootOf T b a)
    (w : GLPoints m ℂ) (f : SplitPoints r ℂ → SplitPoints r ℂ)
    (h : ∀ t, w * T.t t * w⁻¹ = T.t (f t))
    (hw : ∀ t, wtEval b (f t) = (wtEval b t)⁻¹)
    (hk : ∀ t, wtEval b t = 1 → f t = t) (t : SplitPoints r ℂ) :
    f t = t * coEval a (wtEval b t)⁻¹ := by
  obtain ⟨hp,g,_,hg⟩ := hc
  let s := fun x : SplitPoints r ℂ => x * coEval a (wtEval b x)⁻¹
  have hs (x) : wtEval b (s x) = (wtEval b x)⁻¹ := by
    exact (reflected_weight hp x).trans (by simp [wtEval])
  have eq : ∀ x, f (s x) = x := by
    apply normalizer_unique (T := T) (w*g) (fun x => f (s x)) _ b
    · intro x
      rw [hw,hs,inv_inv]
    · intro x hx
      have e : s x = x := by simp [s,hx]; funext i; simp [coEval]
      rw [e,hk x hx]
    · intro x
      rw [← h,show T.t (s x) = _ from (hg x).symm]
      group
  have inv : s (s t) = t := by
    change s t * coEval a (wtEval b (s t))⁻¹ = t
    rw [hs,inv_inv]
    ext i : 1
    simp [s,coEval,mul_assoc]
  simpa only [inv] using eq (s t)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReflectionUnique


section SourcePairNormalizes
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ}
  (φ : RankOne →* GLPoints m ℂ)
  (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
  (hp : RootMap T J b u) (hn : RootMap T J (-b) v)

include hu hv hp hn in
theorem pair_normalizes (t : SplitPoints r ℂ) :
    ∃ s, φ reflection * T.t t * (φ reflection)⁻¹ = T.t s := by
  let w := φ reflection
  have diag (x : ℂˣ) : φ (reflection * scaleRoot x reflection) ∈ T.t.range := by
    apply pair_diagonal φ hu hv hp hn <;>
      rw [show ∀ a b : RankOne, (a*b).val = a.val * b.val from fun _ _ => rfl] <;>
      simp [reflection,scaleRoot,Matrix.mul_apply,Fin.sum_univ_two]
  have e := diag (wtEval b t)
  rw [map_mul,← pair_action φ hu hv hp hn] at e
  have k : w*w ∈ T.t.range := by
    rw [show w*w = φ (reflection * reflection) from (map_mul φ _ _).symm]
    apply pair_diagonal φ hu hv hp hn <;>
      rw [show ∀ a b : RankOne, (a*b).val = a.val * b.val from fun _ _ => rfl] <;>
      simp [reflection,Matrix.mul_apply,Fin.sum_univ_two]
  have l := T.t.range.mul_mem (T.t.range.mul_mem e (show T.t t ∈ T.t.range from ⟨t,rfl⟩))
    (T.t.range.inv_mem k)
  change w * (T.t t * w * (T.t t)⁻¹) * T.t t * (w*w)⁻¹ ∈ T.t.range at l
  rw [show w * (T.t t * w * (T.t t)⁻¹) * T.t t * (w*w)⁻¹ = w * T.t t * w⁻¹ by group] at l
  obtain ⟨s,hs⟩ := l
  exact ⟨s,hs.symm⟩

include hu hv hp hn in
theorem pair_fixes (t : SplitPoints r ℂ) (he : wtEval b t = 1) :
    φ reflection * T.t t * (φ reflection)⁻¹ = T.t t := by
  have e := pair_action φ hu hv hp hn t reflection
  have k : scaleRoot 1 reflection = reflection := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaleRoot,reflection]
  rw [he,k] at e
  exact mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp e).symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairNormalizes


section SourcePairReflects
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ}
  (φ : RankOne →* GLPoints m ℂ)
  (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
  (hp : RootMap T J b u) (hn : RootMap T J (-b) v)


include hu hv hp hn in
theorem pair_inverts (t s : SplitPoints r ℂ)
    (he : φ reflection * T.t t * (φ reflection)⁻¹ = T.t s) :
    wtEval b s = (wtEval b t)⁻¹ := by
  let w := φ reflection
  have e (z : ℂ) : v z = w * u (-z) * w⁻¹ := by
    have k := opposite z
    rw [dagger_elementary] at k
    change negative z = _ at k
    rw [← hv,k,map_mul,map_mul,map_inv,hu]
  have k := hn.2.2.2.2.2.2 s 1
  rw [e,e,← he,mul_one] at k
  change w * T.t t * w⁻¹ * (w * u (-1) * w⁻¹) * (w * T.t t * w⁻¹)⁻¹ =
    w * u _ * w⁻¹ at k
  have p : u ((wtEval b t : ℂ) * (-1)) = u (-(wtEval (-b) s : ℂ)) := by
    apply mul_left_cancel (a := w)
    apply mul_right_cancel (b := w⁻¹)
    rw [← hp.2.2.2.2.2.2,← k]
    group
  obtain ⟨P,hP⟩ := hp.2.2.2.2.2.1
  have d : (wtEval b t : ℂ) * (-1) = -(wtEval (-b) s : ℂ) := by
    rw [← hP ((wtEval b t : ℂ) * (-1)),p,hP]
  have z : wtEval b t = (wtEval b s)⁻¹ := Units.ext (by simpa [wtEval] using d)
  rw [z,inv_inv]

include hu hv hp hn in
theorem pair_reflects {a : Weight r} (hc : CorootOf T b a) (t : SplitPoints r ℂ) :
    φ reflection * T.t t * (φ reflection)⁻¹ = T.t (t * coEval a (wtEval b t)⁻¹) := by
  choose f hf using pair_normalizes φ hu hv hp hn
  have h := reflection_unique hc _ f hf (fun x => pair_inverts φ hu hv hp hn x _ (hf x))
    (fun x hx => T.injective ((hf x).symm.trans (pair_fixes φ hu hv hp hn x hx))) t
  rw [hf,h]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairReflects


section SourcePairMovesWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem reflected_character (x b a : Weight r) (t : SplitPoints r ℂ) :
    wtEval x (t * coEval a (wtEval b t)⁻¹) = wtEval (x - pairing x a • b) t := by
  have e : ∀ y z : SplitPoints r ℂ, wtEval x (y*z) = wtEval x y * wtEval x z := by
    intros
    simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
  rw [e,eval_pair,_root_.inv_zpow]
  simp only [wtEval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,_root_.zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  congr 2
  rw [← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← _root_.zpow_mul,mul_comm]

theorem pair_moves_weight {b a : Weight r} (hb : SimpleWeight D.target D.borel b)
    (hc : CorootOf D.target b a) {u v : ℂ → GLPoints m ℂ}
    (φ : RankOne →* GLPoints m ℂ)
    (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
    (hp : RootMap D.target (neutral B) b u) (hn : RootMap D.target (neutral B) (-b) v)
    (x : Weight r) : MovesWeight D x (x - pairing x a • b) := by
  have h : φ.range ≤ wordSubgroup D := by
    apply pair_range φ hu hv
    · exact fun z => Subgroup.subset_closure (show u z ∈ D.simpleGenerators from
        Or.inr ⟨b,u,z,hb,Or.inl hp,rfl⟩)
    exact fun z => Subgroup.subset_closure (show v z ∈ D.simpleGenerators from
      Or.inr ⟨b,v,z,hb,Or.inr hn,rfl⟩)
  exact ⟨φ reflection,h ⟨_,rfl⟩,fun t => ⟨_,pair_reflects φ hu hv hp hn hc t,
    reflected_character x b a t⟩⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairMovesWeight


section SourceMetricMovesWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem metric_pair {C : PinnedAction D} (hm : ∃ W, MetricExists C W)
    (b : SimpleIndex D) :
    ∃ (v : ℂ → GLPoints m ℂ) (φ : RankOne →* GLPoints m ℂ),
      RootMap D.target (neutral B) (-b.val) v ∧
      (∀ z, φ (elementary z) = C.pin b.val z) ∧ ∀ z, φ (negative z) = v z := by
  let W := hm.choose
  let d := hm.choose_spec.choose
  let H := hm.choose_spec.choose_spec.choose
  have hmtr : RootMetric C W d H := hm.choose_spec.choose_spec.choose_spec
  let q := root_metric_average C W d H hmtr
  let R := q.choose
  have hp : R.val.PosDef := q.choose_spec.1
  have e : GramEquations C W R d := q.choose_spec.2
  have ha (b : SimpleIndex D) : adjRoot R (C.pin b.val) 1 ∈ neutral B := by
    rw [gram_line_one C W R d e]
    exact (W.root b).2.2.2.1 _
  have h := pinned_positive (C := C) b
  have hv := adjRoot_map R h e.1 (ha b)
  obtain ⟨Q,eq⟩ := gram_basis hp
  have heq := adjRoot_pair R h hv
  rw [eq] at heq
  obtain ⟨z,he⟩ := root_bracket_line h hv
  have pos : PositiveCoefficient := Conjectures.GeneralizedRamanujan.AdjointBracketPositive
  obtain ⟨a,hpos,rfl⟩ := pos m Q _ _ z (velocity_nonzero h) (velocity_nilpotent h) heq he
  rw [← negVelocity_eq R h hv] at he
  obtain ⟨t,ht⟩ := norm_onto (C.pinned _ b.property).1 (div_pos (show (0 : ℝ) < 2 by norm_num) hpos)
  have hw : ((‖(wtEval b.val t : ℂ)‖ ^ 2 : ℝ) : ℂ) * (a : ℂ) = 2 := by
    rw [ht,Complex.ofReal_div,Complex.ofReal_ofNat,div_mul_cancel₀ _ (by exact_mod_cast hpos.ne')]
  let P := changeGram R (D.target.t t)
  let u := C.pin b.val
  let v := adjRoot P u
  let E := velocity u
  let N := velocity v
  let Y := E*N-N*E
  have k : RootMap D.target (neutral B) (-b.val) v := by
    apply adjRoot_map _ h (shifted_rotation R e.1 t)
    rw [adjRoot_shift R h e.1]
    exact hv.2.2.2.1 _
  have hr : E*Y = Y*E - (2 : ℂ) • E := by
    have br := bracket_rescale _ _ _ _ he hw
    rw [← negVelocity_shift R h e.1 (ha b) t,negVelocity_eq _ h k] at br
    exact br
  have hx := adjRoot_pair P h k
  have hy := self_bracket P (shifted_positive _ _ hp).isHermitian hx
  obtain ⟨φ,hu,hl⟩ := Conjectures.GeneralizedRamanujan.PairedRootIntegration m u v E Y N
    h.2.1 k.2.1 h.2.2.1 k.2.2.1 (velocity_deriv h) (velocity_deriv k)
    (by unfold Y; abel) hr (dual_bracket P hx hy hr)

  exact ⟨v,φ,k,hu,hl⟩

theorem metric_moves_weight {C : PinnedAction D} (hm : ∃ W, MetricExists C W)
    (b : SimpleIndex D) {c : Weight r} (hc : CorootOf D.target b.val c)
    (x : Weight r) : MovesWeight D x (x - pairing x c • b.val) := by
  obtain ⟨v,φ,k,hu,hl⟩ := metric_pair hm b
  have h := pinned_positive (C := C) b
  exact pair_moves_weight b.property hc φ hu hl h k x

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMetricMovesWeight


section SourceReflectionDescent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem reflection_ne_zero {b a x : Weight r} (hp : pairing b a = 2) (hx : x ≠ 0) :
    x - pairing x a • b ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have e : pairing x a = pairing x a * pairing b a := by
    calc
      _ = pairing (pairing x a • b) a := congrArg (fun y => pairing y a) he
      _ = _ := by simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [hp] at e
  apply hx
  rw [he,show pairing x a = 0 by omega,zero_smul]

def ReflectionDescent (D : BasedDual G B r) (lt : Weight r → Weight r → Prop) : Prop :=
  ∀ x ∈ rootWeights D, ¬ SimpleWeight D.target D.borel x → ¬ SimpleWeight D.target D.borel (-x) →
    ∃ (b : SimpleIndex D) (a : Weight r), CorootOf D.target b.val a ∧
      lt (x - pairing x a • b.val) x

theorem orbit_of_reflections {C : PinnedAction D} (lt : Weight r → Weight r → Prop)
    [IsStrictOrder (Weight r) lt] (hd : ReflectionDescent D lt) (hm : ∃ V, MetricExists C V) :
    SimpleOrbitCover D := by
  apply orbit_of_descent lt
  intro x hx h k
  obtain ⟨b,a,hc,hl⟩ := hd x hx h k
  have he := metric_moves_weight hm b hc x
  obtain ⟨u,hu⟩ := hx
  obtain ⟨g,_,hg⟩ := move_root hu (reflection_ne_zero hc.1 hu.1) he
  exact ⟨_,⟨_,hg⟩,hl,he⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReflectionDescent


section SourceRootFlip
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def rootFlip (b a : Weight r) : Weight r →+ Weight r where
  toFun x := x - pairing x a • b
  map_zero' := by simp [pairing]
  map_add' x y := by
    have h : pairing (x+y) a = pairing x a + pairing y a := by
      simp only [pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    rw [h,add_smul]
    abel

theorem rootFlip_involutive {b a : Weight r} (h : pairing b a = 2) :
    Function.Involutive (rootFlip b a) := by
  intro x
  have e : pairing (x - pairing x a • b) a = pairing x a - pairing x a * pairing b a := by
    simp only [pairing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
      Finset.mul_sum,mul_assoc]
  change x - pairing x a • b - pairing (x - pairing x a • b) a • b = x
  rw [e,h,show pairing x a - pairing x a * 2 = -pairing x a by omega,neg_smul]
  abel

theorem rootFlip_inside {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    (b : SimpleIndex D) {a : Weight r} (hc : CorootOf D.target b.val a) :
    Set.MapsTo (rootFlip b.val a) (rootWeights D) (rootWeights D) := by
  rintro x ⟨u,hu⟩
  obtain ⟨g,_,hg⟩ := move_root hu (reflection_ne_zero hc.1 hu.1) (metric_moves_weight hm b hc x)
  exact ⟨_,hg⟩

abbrev RootPoint (D : BasedDual G B r) := ↥(rootWeights D)

def rootSym (D : BasedDual G B r) := {f : RootPoint D → RootPoint D //
  ∃ L : Weight r →+ Weight r, ∀ x, L x.val = (f x).val}

instance rootSym_finite (D : BasedDual G B r) : Finite (rootSym D) := by
  let : Finite (RootPoint D) := (finite_rootWeights D).to_subtype
  unfold rootSym
  infer_instance

def rootSym.lift (f : rootSym D) := f.property.choose

theorem rootSym.eval (f : rootSym D) (x : RootPoint D) : f.lift x.val = (f.val x).val :=
  f.property.choose_spec x

def rootSym.unit (D : BasedDual G B r) : rootSym D :=
  ⟨id,AddMonoidHom.id _,fun _ => rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootFlip


section SourceRootDot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {L : Weight r →+ Weight r} (h : Set.MapsTo L (rootWeights D) (rootWeights D))

def rootSym.pre (f : rootSym D) : rootSym D :=
  ⟨fun x => f.val ⟨L x.val,h x.property⟩, f.lift.comp L,
    fun x => f.eval ⟨L x.val,h x.property⟩⟩

def rootSym.swap (hi : Function.Involutive L) : rootSym D ≃ rootSym D :=
  (show Function.Involutive (rootSym.pre h) by
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (Subtype.ext (hi x.val))).toPerm

noncomputable instance sym_fintype (D : BasedDual G B r) : Fintype (rootSym D) :=
  Fintype.ofFinite _

def rootDot (D : BasedDual G B r) (x y : Weight r) : ℤ :=
  ∑ f : rootSym D, pairing (f.lift x) (f.lift y)

include h in
theorem rootDot_invariant (hi : Function.Involutive L) {x y : Weight r}
    (hx : x ∈ rootWeights D) (hy : y ∈ rootWeights D) :
    rootDot D (L x) (L y) = rootDot D x y := by
  apply Fintype.sum_equiv (rootSym.swap h hi)
  intro f
  have e (z : Weight r) (hz : z ∈ rootWeights D) :
      (rootSym.swap h hi f).lift z = f.lift (L z) :=
    ((rootSym.swap h hi f).eval ⟨z,hz⟩).trans (f.eval ⟨_,h hz⟩).symm
  rw [e x hx,e y hy]

theorem rootDot_pos {x : Weight r} (hx : x ∈ rootWeights D) : 0 < rootDot D x x := by
  have hn : x ≠ 0 := hx.choose_spec.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  apply Finset.sum_pos'
  · exact fun f _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine ⟨rootSym.unit D,Finset.mem_univ _,?_⟩
  have he : (rootSym.unit D).lift x = x := (rootSym.unit D).eval ⟨x,hx⟩
  rw [he]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootDot


section SourceRootDotCoroot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem borel_is_root {x : Weight r} (h : Positive D.target D.borel x) :
    x ∈ rootWeights D := by
  obtain ⟨u,hu,hz,ha,hi,ht⟩ := h
  exact ⟨u,hu,hz,ha,fun z => D.definedBorel.1 (hi z),ht⟩

theorem rootDot_add (D : BasedDual G B r) (x y z : Weight r) :
    rootDot D (x+y) z = rootDot D x z + rootDot D y z := by
  simp only [rootDot,map_add,pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem rootDot_flip (D : BasedDual G B r) (x b : Weight r) (d : ℤ) :
    rootDot D (x - d • b) (-b) = d * rootDot D b b - rootDot D x b := by
  simp only [rootDot,map_sub,map_zsmul,map_neg,pairing,Pi.sub_apply,Pi.smul_apply,
    Pi.neg_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rootDot_coroot {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    (b : SimpleIndex D) {a x : Weight r} (hc : CorootOf D.target b.val a)
    (hx : x ∈ rootWeights D) :
    pairing x a * rootDot D b.val b.val = 2 * rootDot D x b.val := by
  have e := rootDot_invariant (rootFlip_inside hm b hc) (rootFlip_involutive hc.1)
    hx (borel_is_root b.property.1)
  have he : rootFlip b.val a b.val = -b.val := by
    change b.val - pairing b.val a • b.val = -b.val
    rw [hc.1]; abel
  rw [he] at e
  change rootDot D (x - pairing x a • b.val) (-b.val) = _ at e
  rw [rootDot_flip] at e
  omega

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootDotCoroot


section SourcePositiveCoroot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

abbrev BorelWeight (D : BasedDual G B r) (x : Weight r) := Positive D.target D.borel x

def PositiveHeight (D : BasedDual G B r) (H : Weight r →+ ℤ) :=
  ∀ x, BorelWeight D x → 0 < H x

theorem borel_induction {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    {P : Weight r → Prop} (hs : ∀ b : SimpleIndex D, P b.val)
    (ha : ∀ x y, BorelWeight D x → BorelWeight D y → P x → P y → P (x+y))
    {x : Weight r} (hx : BorelWeight D x) : P x := by
  induction x using (measure fun z => (H z).toNat).wf.induction with
  | h x ih =>
    by_cases he : SimpleWeight D.target D.borel x
    · exact hs ⟨x,he⟩
    have h : ∃ y z, BorelWeight D y ∧ BorelWeight D z ∧ y+z = x := by
      by_contra e
      exact he ⟨hx,e⟩
    obtain ⟨y,z,hy,hz,rfl⟩ := h
    have a := hh y hy
    have b := hh z hz
    refine ha y z hy hz (ih y ?_ hy) (ih z ?_ hz)
    · change (H y).toNat < (H (y+z)).toNat
      rw [map_add]; omega
    change (H z).toNat < (H (y+z)).toNat
    rw [map_add]; omega

theorem positive_coroot {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) {x : Weight r} (hx : BorelWeight D x) :
    ∃ (b : SimpleIndex D) (a : Weight r), CorootOf D.target b.val a ∧ 0 < pairing x a := by
  by_contra! h
  have hs (b : SimpleIndex D) : rootDot D b.val x ≤ 0 := by
    obtain ⟨a,ha⟩ := D.hasDualCoroot _ b.property
    have e := rootDot_coroot hm b ha (borel_is_root hx)
    have k := mul_nonpos_of_nonpos_of_nonneg (h b a ha) (rootDot_pos (borel_is_root b.property.1)).le
    rw [show rootDot D b.val x = rootDot D x b.val from
      Finset.sum_congr rfl fun _ _ => pairing_comm _ _]
    omega
  apply (rootDot_pos (borel_is_root hx)).not_ge
  exact borel_induction hh (P := fun y => rootDot D y x ≤ 0) hs
    (fun y z _ _ hy hz => by rw [rootDot_add]; exact add_nonpos hy hz) hx

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePositiveCoroot


section SourceSimpleSeparator
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def rationalWeight (r : ℕ) : Weight r →+ (Fin r → ℚ) where
  toFun x := fun j => (x j : ℚ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem simple_separator (hi : IndependentSimple D) (b : SimpleIndex D) :
    ∃ l : Weight r →+ ℚ, l b.val = 0 ∧ ∀ c : SimpleIndex D, c ≠ b → l c.val = 1 := by
  classical
  let v := fun c : SimpleIndex D => rationalWeight r c.val
  have hv : LinearIndependent ℚ v := hi
  let h := hv.linearIndepOn_id
  let E := Module.Basis.extend h
  let w := fun x : ↥(h.extend (Set.subset_univ _)) => if x.val = v b then (0 : ℚ) else 1
  let l := (E.constr ℚ w).toAddMonoidHom.comp (rationalWeight r)
  have e (c : SimpleIndex D) : l c.val = if v c = v b then 0 else 1 := by
    let t : ↥(h.extend (Set.subset_univ _)) :=
      ⟨v c,h.subset_extend _ (Set.mem_range_self c)⟩
    change E.constr ℚ w (v c) = w t
    rw [show v c = E t from (Module.Basis.extend_apply_self h t).symm]
    exact E.constr_basis ℚ w t
  refine ⟨l,by simp [e],fun c hc => ?_⟩
  simp [e,hv.injective.eq_iff,hc]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSimpleSeparator


section SourceReflectedPositive
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def ReducedSimpleRays (D : BasedDual G B r) : Prop :=
  ∀ (b : SimpleIndex D) (n : ℕ), BorelWeight D (n • b.val) → n = 1

def BorelSigns (D : BasedDual G B r) : Prop :=
  ∀ x ∈ rootWeights D, BorelWeight D x ∨ BorelWeight D (-x)

theorem ray_or_positive {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    {b : SimpleIndex D} {l : Weight r →+ ℚ}
    (hb : l b.val = 0) (hl : ∀ c : SimpleIndex D, c ≠ b → l c.val = 1)
    {x : Weight r} (hx : BorelWeight D x) :
    0 < l x ∨ (l x = 0 ∧ ∃ n : ℕ, x = n • b.val) := by
  refine borel_induction hh (P := fun y => 0 < l y ∨ (l y = 0 ∧ ∃ n : ℕ, y = n • b.val))
    ?_ ?_ hx
  · intro c
    by_cases h : c = b
    · subst c; exact Or.inr ⟨hb,1,by simp⟩
    exact Or.inl (by rw [hl c h]; norm_num)
  intro y z _ _ hy hz
  rw [map_add]
  rcases hy with hy | ⟨hy,n,rfl⟩ <;> rcases hz with hz | ⟨hz,m,rfl⟩
  · exact Or.inl (add_pos hy hz)
  · exact Or.inl (by rwa [hz,add_zero])
  · exact Or.inl (by rwa [hy,zero_add])
  exact Or.inr ⟨by rw [hy,hz,add_zero],n+m,(add_smul n m b.val).symm⟩

theorem reflected_positive {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) (hs : BorelSigns D)
    (hi : IndependentSimple D) (hr : ReducedSimpleRays D) {x : Weight r}
    (hx : BorelWeight D x) (hn : ¬ SimpleWeight D.target D.borel x)
    (b : SimpleIndex D) {a : Weight r} (hc : CorootOf D.target b.val a) :
    BorelWeight D (x - pairing x a • b.val) := by
  obtain ⟨l,hb,hl⟩ := simple_separator hi b
  have hp : 0 < l x := by
    rcases ray_or_positive hh hb hl hx with h | ⟨_,n,rfl⟩
    · exact h
    rw [hr b n hx,one_smul] at hn
    exact (hn b.property).elim
  rcases hs _ (rootFlip_inside hm b hc (borel_is_root hx)) with h | h
  · exact h
  change BorelWeight D (-(x - pairing x a • b.val)) at h
  have k : 0 ≤ l (-(x - pairing x a • b.val)) :=
    (ray_or_positive hh hb hl h).elim (fun e => e.le) (fun e => e.1.ge)
  simp only [map_neg,map_sub,map_zsmul,hb,smul_zero,sub_zero,neg_nonneg] at k
  exact (hp.not_ge k).elim

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReflectedPositive


section SourceHeightDescent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def heightLt (H : Weight r →+ ℤ) (x y : Weight r) := |H x| < |H y|

instance height_order (H : Weight r →+ ℤ) : IsStrictOrder (Weight r) (heightLt H) where
  irrefl _ := lt_irrefl _
  trans _ _ _ h k := lt_trans h k

variable {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) (hs : BorelSigns D)
    (hi : IndependentSimple D) (hr : ReducedSimpleRays D)

include hm hh hs hi hr in
theorem positive_step {x : Weight r} (hx : BorelWeight D x)
    (hn : ¬ SimpleWeight D.target D.borel x) :
    ∃ (b : SimpleIndex D) (a : Weight r), CorootOf D.target b.val a ∧
      heightLt H (x - pairing x a • b.val) x := by
  obtain ⟨b,a,hc,hp⟩ := positive_coroot hm hh hx
  refine ⟨b,a,hc,?_⟩
  have h := hh _ (reflected_positive hm hh hs hi hr hx hn b hc)
  unfold heightLt
  rw [abs_of_pos h,abs_of_pos (hh _ hx),map_sub,map_zsmul,smul_eq_mul]
  exact sub_lt_self _ (mul_pos hp (hh _ b.property.1))

include hm hh hs hi hr in
theorem height_descent : ReflectionDescent D (heightLt H) := by
  intro x hx hn hk
  rcases hs x hx with h | h
  · exact positive_step hm hh hs hi hr h hn
  obtain ⟨b,a,hc,hlt⟩ := positive_step hm hh hs hi hr h hk
  refine ⟨b,a,hc,?_⟩
  change |H (rootFlip b.val a (-x))| < |H (-x)| at hlt
  rw [map_neg,map_neg,map_neg,abs_neg,abs_neg] at hlt
  exact hlt

include hm hh hs hi hr in
theorem orbit_of_height : SimpleOrbitCover D :=
  orbit_of_reflections _ (height_descent hm hh hs hi hr) hm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceHeightDescent


section SourceMultipleDerivative
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration PolynomialFlow

theorem multiple_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (Y E N : Module.End ℂ V) (hne : E ≠ 0) (n : ℕ)
    (h : ∀ z, ∃ c : ℂˣ, conjMap (exponentialUnit Y z) E = (c : ℂ) • E ∧
      conjMap (exponentialUnit Y z) N = ((c : ℂ)^n) • N)
    (d : ℂ) (hd : Y * E - E * Y = d • E) :
    Y * N - N * Y = ((n : ℂ)*d) • N := by
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ E).mp hne)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro k
  have e : (fun z => l (conjMap (exponentialUnit Y z) E) ^ n * k N) =
      fun z => l E ^ n * k (conjMap (exponentialUnit Y z) N) := by
    funext z
    obtain ⟨c,a,b⟩ := h z
    rw [a,b,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_pow]
    ring
  have a := (((conjugation_velocity Y E) l).pow n).mul_const (k N)
  have b := ((conjugation_velocity Y N) k).const_mul (l E ^ n)
  have q := a.unique (e.symm ▸ b)
  have z : exponentialUnit Y 0 = 1 := Units.ext (expLine_zero Y)
  have u (X : Module.End ℂ V) : conjMap (exponentialUnit Y 0) X = X := by
    rw [z]
    change (1 : Module.End ℂ V) * X * ((1 : (Module.End ℂ V)ˣ)⁻¹).val = X
    simp
  simp only [u,hd,map_smul,smul_eq_mul] at q
  rw [map_sub,map_smul,smul_eq_mul]
  apply mul_left_cancel₀ (pow_ne_zero n hl)
  cases n with
  | zero => simpa using q.symm
  | succ n =>
    simp only [Nat.add_sub_cancel,pow_succ] at q ⊢
    linear_combination -q

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMultipleDerivative


section SourceMultipleBracketWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing

theorem multiple_bracket_weight (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) {n : ℕ} (hw : RootMap T (neutral B) (n • b) w)
    (d : ℂ) (hd : let Y := velocity u * velocity v - velocity v * velocity u
                  Y * velocity u - velocity u * Y = d • velocity u) :
    let Y := velocity u * velocity v - velocity v * velocity u
    Y * velocity w - velocity w * Y = ((n : ℂ)*d) • velocity w := by
  dsimp only at hd ⊢
  apply Matrix.toLinAlgEquiv'.injective
  simp only [map_sub,map_mul,map_smul]
  apply multiple_derivative
  · exact (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr (velocity_nonzero hu)
  · intro z
    obtain ⟨t,e⟩ := exp_in_torus (pair_tangent hu hv) (fixed_bracket hu hv) z
    refine ⟨wtEval b t,?_,?_⟩
    · rw [← e]
      exact lin_weight hu t
    · rw [← e,lin_weight hw t]
      have k : wtEval (n • b) t = wtEval b t ^ n := by
        simp only [wtEval,Pi.smul_apply,nsmul_eq_mul,← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro i _
        rw [mul_comm, _root_.zpow_mul, zpow_natCast]
      rw [k,Units.val_pow_eq_pow_val]
  · simpa only [map_sub,map_mul,map_smul] using congrArg Matrix.toLinAlgEquiv' hd

theorem multiple_sl2 (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) {n : ℕ} (hw : RootMap T (neutral B) (n • b) w)
    {a : ℂ} (hs : IsSl2Triple ⁅velocity u, a • velocity v⁆ (velocity u) (a • velocity v)) :
    ⁅⁅velocity u, a • velocity v⁆, velocity w⁆ = (2 * (n : ℂ)) • velocity w := by
  obtain ⟨d,hd⟩ := root_bracket_line hu hv
  have h : ⁅⁅velocity u, a • velocity v⁆, velocity u⁆ = (2 : ℂ) • velocity u := by
    rw [hs.lie_h_e_nsmul,two_smul,two_smul]
  rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket,hd,smul_smul] at h
  have he := smul_left_injective ℂ (velocity_nonzero hu) h
  rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket,multiple_bracket_weight hu hv hw d hd,smul_smul,
      mul_left_comm,he,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMultipleBracketWeight


section SourceRootDirectionBracket
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



def direction (T : TorusChart r (neutral B)) (b : Weight r) (X : Square m) : Prop :=
  Tangent B.J (lin X) ∧ ∀ t, (T.t t).val * X = (wtEval b t : ℂ) • (X * (T.t t).val)

theorem root_direction (hu : RootMap T (neutral B) b u) : direction T b (velocity u) := by
  refine ⟨root_tangent hu,fun t => ?_⟩
  have e := congrArg (fun M => M * (T.t t).val) (velocity_weight hu t)
  simpa only [actMatrix,mul_assoc,Units.inv_mul,mul_one,smul_mul_assoc] using e

theorem direction.scale {X : Square m} (hx : direction T b X) (c : ℂ) :
    direction T b (c • X) := by
  constructor
  · unfold lin
    rw [map_smul]
    intro p hp
    have h := (show HasDerivAt _ _ ((0 : ℂ) * c) by simpa using hx.1 p hp :
      HasDerivAt (fun t : ℂ => test p (1 + t • lin X)) 0 ((0 : ℂ) * c))
    simpa only [Function.comp_def,smul_smul,smul_zero] using!
      h.scomp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).mul_const c)
  intro t
  rw [mul_smul_comm,hx.2,smul_mul_assoc,smul_comm]

theorem direction.bracket {X Y : Square m} {a : Weight r}
    (hx : direction T b X) (hy : direction T a Y) : direction T (b+a) ⁅X,Y⁆ := by
  rw [LieRing.of_associative_ring_bracket]
  constructor
  · unfold lin
    rw [map_sub,map_mul,map_mul]
    exact Conjectures.GeneralizedRamanujan.TangentCommutator _ _ _ _ hx.1 hy.1
  intro t
  rw [show wtEval (b+a) t = wtEval b t * wtEval a t by
    simp [wtEval,_root_.zpow_add,Finset.prod_mul_distrib],Units.val_mul]
  rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc (T.t t).val Y,hx.2,hy.2,
    smul_mul_assoc,smul_mul_assoc,mul_assoc,mul_assoc Y,hy.2,hx.2,
    mul_smul_comm,mul_smul_comm,smul_smul,smul_smul,mul_comm (wtEval a t : ℂ),
    smul_sub,mul_assoc,mul_assoc]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootDirectionBracket


section SourceRootDirectionPrimitive
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



theorem direction.zero_line {Y : Square m} (hy : direction T 0 Y)
    (hv : RootMap T (neutral B) b v) (a : ℂ) :
    ∃ c : ℂ, ⁅a • velocity v,Y⁆ = c • (a • velocity v) := by
  have hc (t) : Commute (asGL m (T.t t)).val (lin Y) := by
    have k := hy.2 t
    simp [wtEval] at k
    have e := congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) k
    rw [map_mul,map_mul] at e
    exact e
  have h (z : ℂ) : ∃ c : ℂ, conjMap (exponentialUnit (lin Y) z) (lin (velocity v)) =
      c • lin (velocity v) := by
    obtain ⟨t,e⟩ := exp_in_torus hy.1 hc z
    rw [← e]
    exact ⟨_,lin_weight hv t⟩
  obtain ⟨c,hc'⟩ := tangent_preserves_line _ _ h
  have e : ⁅Y,velocity v⁆ = c • velocity v := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [LieRing.of_associative_ring_bracket,map_sub,map_mul,map_mul,map_smul]
    exact hc'
  exact ⟨-c,by rw [← lie_skew,lie_smul,e,smul_comm,neg_smul]⟩

theorem direction.primitive {H E X : Square m} {a : ℂ}
    (hv : RootMap T (neutral B) (-b) v)
    (hs : IsSl2Triple H E (a • velocity v))
    (hx : direction T b X) (he : ⁅H,X⁆ = (2 : ℂ) • X) : ⁅E,X⁆ = 0 := by
  have hy := ((root_direction hv).scale a).bracket hx
  rw [neg_add_cancel] at hy
  obtain ⟨c,hc⟩ := hy.zero_line hv a
  have k : ⁅-H,X⁆ = (-2 : ℂ) • X := by rw [neg_lie,he,neg_smul]
  have w := (community_criterion _ _ _ _ hs.symm X (-c/2) k).mpr
    (by rw [hc,show -2 * (-c/2) = c by ring])
  rw [w,lie_smul,lie_self,smul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootDirectionPrimitive


section SourceLowerToSimple
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



theorem lower_to_simple {H E X : Square m} {a : ℂ}
    (hv : RootMap T (neutral B) (-b) v) (hs : IsSl2Triple H E (a • velocity v))
    (k : ℕ) (hx : direction T ((k+1) • b) X)
    (he : ⁅H,X⁆ = (2 * ((k : ℂ)+1)) • X) :
    ⁅E, ((fun y : Square m => ⁅a • velocity v,y⁆)^[k]) X⁆ = 0 := by
  induction k generalizing X with
  | zero =>
    simp only [zero_add,one_smul] at hx
    simp only [Nat.cast_zero,zero_add,mul_one] at he
    exact direction.primitive hv hs hx he
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    · have h := ((root_direction hv).scale a).bracket hx
      rw [succ_nsmul,add_comm _ b,neg_add_cancel_left] at h
      exact h
    rw [leibniz_lie,hs.lie_h_f_nsmul,neg_lie,nsmul_lie,he,lie_smul,two_smul,Nat.cast_succ]
    module

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceLowerToSimple


section SourceReducedOfLowered
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

attribute [local instance 100] LieRing.ofAssociativeRing

def LoweredCriterion : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] (h e f : L),
    IsSl2Triple h e f → ∀ (n : ℕ), 2 ≤ n → ∀ x : L, ⁅h, x⁆ = (2 * (n : ℂ)) • x →
    ⁅e, ((fun y : L => ⁅f, y⁆)^[n - 1]) x⁆ = 0 → x = 0

theorem metric_simple_triple {C : PinnedAction D} (hm : ∃ W, MetricExists C W)
    (b : SimpleIndex D) :
    ∃ (v : ℂ → GLPoints m ℂ) (a : ℂ), RootMap D.target (neutral B) (-b.val) v ∧
      IsSl2Triple ⁅velocity (C.pin b.val), a • velocity v⁆ (velocity (C.pin b.val)) (a • velocity v) := by
  let W := hm.choose
  let d := hm.choose_spec.choose
  let H := hm.choose_spec.choose_spec.choose
  have hmtr : RootMetric C W d H := hm.choose_spec.choose_spec.choose_spec
  let q := root_metric_average C W d H hmtr
  let R := q.choose
  have hp : R.val.PosDef := q.choose_spec.1
  have e : GramEquations C W R d := q.choose_spec.2
  have ha (b : SimpleIndex D) : adjRoot R (C.pin b.val) 1 ∈ neutral B := by
    rw [gram_line_one C W R d e]
    exact (W.root b).2.2.2.1 _
  have h := pinned_positive (C := C) b
  have hv := adjRoot_map R h e.1 (ha b)
  obtain ⟨Q,eq⟩ := gram_basis hp
  have heq := adjRoot_pair R h hv
  rw [eq] at heq
  obtain ⟨z,he⟩ := root_bracket_line h hv
  have pos : PositiveCoefficient := Conjectures.GeneralizedRamanujan.AdjointBracketPositive
  obtain ⟨a,hpos,rfl⟩ := pos m Q _ _ z (velocity_nonzero h) (velocity_nilpotent h) heq he
  obtain ⟨c,hc,_⟩ := root_sl2 h hv ⟨(a : ℂ),by exact_mod_cast hpos.ne',he⟩
  exact ⟨_,c,hv,hc⟩

theorem multiple_impossible (crit : LoweredCriterion)
    {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ} {a : ℂ}
    (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (hs : IsSl2Triple ⁅velocity u, a • velocity v⁆ (velocity u) (a • velocity v))
    (k : ℕ) (hk : 2 ≤ k+1) (hw : RootMap T (neutral B) ((k+1) • b) w) : False := by
  have he := multiple_sl2 hu hv hw hs
  have e := he
  rw [Nat.cast_add,Nat.cast_one] at e
  have hl := lower_to_simple hv hs k (root_direction hw) e
  exact velocity_nonzero hw (crit _ _ _ _ hs (k+1) hk _ he hl)

theorem reduced_of_lowered (crit : LoweredCriterion) {C : PinnedAction D}
    (hm : ∃ W, MetricExists C W) : ReducedSimpleRays D := by
  intro b k hx
  obtain ⟨w,hw⟩ := borel_is_root hx
  cases k with
  | zero => exact (hw.1 (zero_smul _ _)).elim
  | succ k =>
    by_contra hn
    obtain ⟨v,a,hv,hs⟩ := metric_simple_triple hm b
    exact multiple_impossible crit (pinned_positive (C := C) b) hv hs k (by omega) hw

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReducedOfLowered


section SourceDistinctCommute
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



theorem direction.to_root {X : Square m} (h : direction T b X) (hx : X ≠ 0) (hb : b ≠ 0) :
    RootMap T (neutral B) b (expMatrix X) := by
  have he (t) : actMatrix (T.t t) X = (wtEval b t : ℂ) • X := by
    unfold actMatrix
    rw [h.2,smul_mul_assoc,mul_assoc,Units.mul_inv,mul_one]
  have hn : IsNilpotent X := by
    obtain ⟨t,e⟩ := weight_onto hb (Units.mk0 (1/2 : ℂ) (by norm_num))
    have k := he t
    rw [e,Units.val_mk0] at k
    exact scaledNilpotent (T.t t) X (1/2) (by norm_num) (by norm_num) k
  refine ⟨hb,?_,?_,?_,exp_polynomial hn,exp_inverse_polynomial hx hn,
    fun t => exp_conjugate hn _ _ (he t)⟩
  · have e : exponentialUnit (lin X) 0 = 1 := Units.ext (expLine_zero _)
    rw [expMatrix,e,map_one]
  · intro x y
    unfold expMatrix
    rw [← map_mul]
    exact congrArg (asGL m).symm (Units.ext (expLine_add (lin X) x y))
  · intro z
    change asGL m (expMatrix X z) ∈ B.J
    rw [expMatrix,MulEquiv.apply_symm_apply]
    exact exponential_mem B.closed h.1 z

theorem distinct_commute {n : ℕ} {G : QuasiSplitModel F n} {D : BasedDual G B r}
    (hs : BorelSigns D) {x y : SimpleIndex D} (hne : x ≠ y)
    (hu : RootMap D.target (neutral B) x.val u) (hv : RootMap D.target (neutral B) (-y.val) v) :
    Commute (velocity u) (velocity v) := by
  by_contra h
  have hk : ⁅velocity u,velocity v⁆ ≠ 0 := by
    rw [LieRing.of_associative_ring_bracket]
    exact sub_ne_zero.mpr h
  have hz : x.val + -y.val ≠ 0 := sub_ne_zero.mpr (fun e => hne (Subtype.ext e))
  have he := ((root_direction hu).bracket (root_direction hv)).to_root hk hz
  rcases hs _ ⟨_,he⟩ with a | a
  · exact x.property.2 ⟨_,_,a,y.property.1,by abel⟩
  exact y.property.2 ⟨_,_,a,x.property.1,by abel⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDistinctCommute


section SourceReciprocalZero
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



open Filter Bornology
open scoped Topology Matrix.Norms.Operator

theorem reciprocal_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {f g : ℂ → V} (hf : Differentiable ℂ f) (hg : Continuous g)
    {k : ℤ} (hk : 0 < k) (he : ∀ z : ℂˣ, f z = ((z : ℂ) ^ (-k)) • g (z : ℂ)⁻¹) :
    f 0 = 0 := by
  apply hf.apply_eq_of_tendsto_cocompact
  rw [← Metric.cobounded_eq_cocompact]
  have h : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have a := (h.pow k.toNat).smul ((hg.tendsto _).comp h)
  rw [zero_pow (by omega : k.toNat ≠ 0),zero_smul] at a
  apply a.congr'
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with x hx
  change (x⁻¹ ^ k.toNat) • g x⁻¹ = f x
  have e := he (Units.mk0 x hx)
  rw [Units.val_mk0,_root_.zpow_neg,← _root_.inv_zpow] at e
  rw [← zpow_natCast,Int.toNat_of_nonneg hk.le]
  exact e.symm

theorem root_action_entire (hu : RootMap T (neutral B) b u) (X : Square m) :
    Differentiable ℂ (fun z => actMatrix (u z) X) := by
  have h : Differentiable ℂ (fun z => (u z).val) :=
    fun z => (line_derivative_right hu z).differentiableAt
  have e (z : ℂ) : (u z)⁻¹ = u (-z) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hu.2.2.1,add_neg_cancel,hu.2.1]
  simp only [actMatrix,e]
  exact (h.mul_const X).mul (h.comp (differentiable_id.neg))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReciprocalZero


section SourceCommuteFixed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



open scoped Matrix.Norms.Operator
theorem commute_fixed (hv : RootMap T (neutral B) b v) {X : Square m}
    (h : Commute X (velocity v)) (z : ℂ) : actMatrix (v z) X = X := by
  let f := fun t : ℂ => (v t).val * X * (v (-t)).val
  have hd (t : ℂ) : HasDerivAt f 0 t := by
    have a := (line_derivative_left hv (-t)).scomp t (hasDerivAt_id' t).neg
    have k := ((line_derivative_right hv t).mul_const X).mul a
    simpa only [f,Function.comp_def,Pi.neg_apply,Pi.mul_def,neg_one_smul,mul_neg,
      mul_assoc,← mul_assoc (velocity v) X,h.eq.symm,add_neg_cancel] using! k
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) z 0
  have k : (v z)⁻¹ = v (-z) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hv.2.2.1,add_neg_cancel,hv.2.1]
  rw [actMatrix,k]
  simpa only [f,neg_zero,hv.2.1,Units.val_one,one_mul,mul_one] using e

theorem scale_reflection_factor (z : ℂˣ) :
    scaleRoot z reflection = negative (↑z⁻¹) * elementary (-(z : ℂ)) * negative (↑z⁻¹) := by
  apply Subtype.ext
  have e (a b : RankOne) : (a*b).val = a.val*b.val := rfl
  rw [e,e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleRoot,reflection,negative,elementary,SpecialLinearGroup.transvection_coe,
      Matrix.mul_apply,Fin.sum_univ_two,single_apply]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCommuteFixed


section SourceScaledAction
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



variable (φ : RankOne →* GLPoints m ℂ)
  (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
  (hp : RootMap T (neutral B) b u) (hn : RootMap T (neutral B) (-b) v)

theorem matrixAct_product (g h : GLPoints m ℂ) (X : Square m) :
    actMatrix g (actMatrix h X) = actMatrix (g * h) X := by
  simp only [actMatrix, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

theorem matrixAct_smul (g : GLPoints m ℂ) (z : ℂ) (X : Square m) :
    actMatrix g (z • X) = z • actMatrix g X := by
  simp only [actMatrix, Matrix.mul_smul, Matrix.smul_mul]

include hu hv hp hn in
theorem scaled_action {a x : Weight r} (hc : CorootOf T b a)
    (hw : RootMap T (neutral B) x w) (z : ℂˣ) :
    actMatrix (φ (scaleRoot z reflection)) (velocity w) =
      ((z : ℂ) ^ (-pairing x a)) • actMatrix (φ reflection) (velocity w) := by
  obtain ⟨t,ht⟩ := weight_onto hp.1 z⁻¹
  let s := t * coEval a (wtEval b t)⁻¹
  have he : wtEval b s = z := by
    change wtEval b (_ * _) = _
    rw [reflected_weight hc.1,show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval],ht,inv_inv]
  have hq : wtEval x s = wtEval x t * z ^ pairing x a := by
    have e (p q : SplitPoints r ℂ) : wtEval x (p*q) = wtEval x p * wtEval x q := by
      simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
    unfold s
    rw [e,eval_pair,ht,inv_inv]
  have g : φ (scaleRoot z reflection) = φ reflection * T.t (t*s⁻¹) := by
    have k := pair_action φ hu hv hp hn s reflection
    rw [he] at k
    rw [← k,map_mul T.t t s⁻¹,map_inv]
    have e : φ reflection * T.t t * (φ reflection)⁻¹ = T.t s := pair_reflects φ hu hv hp hn hc t
    rw [← e]
    group
  have p : wtEval x (t*s⁻¹) = z ^ (-pairing x a) := by
    rw [show wtEval x (t*s⁻¹) = wtEval x t * (wtEval x s)⁻¹ by
      simp [wtEval,mul_zpow,Finset.prod_mul_distrib],hq,_root_.zpow_neg]
    rw [_root_.mul_inv_rev,mul_comm (wtEval x t),mul_assoc,inv_mul_cancel,mul_one]
  have q : actMatrix (T.t (t*s⁻¹)) (velocity w) = (wtEval x (t*s⁻¹) : ℂ) • velocity w :=
    velocity_weight hw _
  rw [g,← matrixAct_product,q,p,Units.val_zpow_eq_zpow_val,matrixAct_smul]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceScaledAction


section SourcePairObtuse
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



variable (φ : RankOne →* GLPoints m ℂ)
  (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
  (hp : RootMap T (neutral B) b u) (hn : RootMap T (neutral B) (-b) v)


open scoped Matrix.Norms.Operator
include hu hv hp hn in
theorem pair_obtuse {a x : Weight r} (hc : CorootOf T b a)
    (hw : RootMap T (neutral B) x w) (h : Commute (velocity w) (velocity v)) :
    pairing x a ≤ 0 := by
  by_contra! hk
  let X := velocity w
  let Y := actMatrix (φ reflection) X
  have e (z : ℂˣ) : actMatrix (u (-(z : ℂ))) X =
      ((z : ℂ) ^ (-pairing x a)) • actMatrix (v (-(z : ℂ)⁻¹)) Y := by
    have k : v (-(z : ℂ)⁻¹) * φ (scaleRoot z reflection) = u (-(z : ℂ)) * v (↑z⁻¹) := by
      rw [scale_reflection_factor,map_mul,map_mul,hv,hu,← mul_assoc,← mul_assoc,
        ← hn.2.2.1,Units.val_inv_eq_inv_val,neg_add_cancel,hn.2.1,one_mul]
    have p := congrArg (fun g => actMatrix g X) k
    rw [← matrixAct_product,← matrixAct_product,show actMatrix (v _) X = X from commute_fixed hn h _] at p
    have he : actMatrix (φ (scaleRoot z reflection)) X = ((z : ℂ) ^ (-pairing x a)) • Y :=
      scaled_action φ hu hv hp hn hc hw z
    rw [he,matrixAct_smul] at p
    exact p.symm
  have u' : Differentiable ℂ (fun z => actMatrix (u (-z)) X) :=
    (root_action_entire hp X).comp differentiable_id.neg
  have v' : Continuous (fun z => actMatrix (v (-z)) Y) :=
    ((root_action_entire hn Y).comp differentiable_id.neg).continuous
  have l := reciprocal_zero u' v' hk e
  apply velocity_nonzero hw
  simpa [actMatrix,hp.2.1,X] using l

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairObtuse


section SourceProjectedSeparator
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem simple_obtuse {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    (hs : BorelSigns D) {x b : SimpleIndex D} (hne : x ≠ b)
    {a : Weight r} (hc : CorootOf D.target b.val a) :
    pairing x.val a ≤ 0 := by
  obtain ⟨v,φ,hv,hu,hl⟩ := metric_pair hm b
  have hx := pinned_positive (C := C) x
  exact pair_obtuse φ hu hl (pinned_positive (C := C) b) hv hc hx
    (distinct_commute hs hne hx hv)

def projectedHeight (H : Weight r →+ ℤ) (b a : Weight r) : Weight r →+ ℤ where
  toFun x := 2 * H x - pairing x a * H b
  map_zero' := by simp [pairing]
  map_add' x y := by
    rw [map_add,show pairing (x+y) a = pairing x a + pairing y a by
      simp only [pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]]
    ring

theorem projected_separator {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) (hs : BorelSigns D) (b : SimpleIndex D) :
    ∃ l : Weight r →+ ℤ, l b.val = 0 ∧ ∀ c : SimpleIndex D, c ≠ b → 0 < l c.val := by
  obtain ⟨a,hc⟩ := D.hasDualCoroot _ b.property
  refine ⟨projectedHeight H b.val a,?_,fun c he => ?_⟩
  · change 2 * H b.val - pairing b.val a * H b.val = 0
    rw [hc.1,sub_self]
  change 0 < 2 * H c.val - pairing c.val a * H b.val
  have h := mul_nonpos_of_nonpos_of_nonneg (simple_obtuse hm hs he hc) (hh _ b.property.1).le
  have k := hh _ c.property.1
  omega

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceProjectedSeparator


section SourceProjectedDescent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem projected_ray_or_positive {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    {b : SimpleIndex D} {l : Weight r →+ ℤ}
    (hb : l b.val = 0) (hl : ∀ c : SimpleIndex D, c ≠ b → 0 < l c.val)
    {x : Weight r} (hx : BorelWeight D x) :
    0 < l x ∨ (l x = 0 ∧ ∃ n : ℕ, x = n • b.val) := by
  refine borel_induction hh (P := fun y => 0 < l y ∨ (l y = 0 ∧ ∃ n : ℕ, y = n • b.val))
    ?_ ?_ hx
  · intro c
    by_cases h : c = b
    · subst c; exact Or.inr ⟨hb,1,by simp⟩
    exact Or.inl (hl c h)
  intro y z _ _ hy hz
  rw [map_add]
  rcases hy with hy | ⟨hy,n,rfl⟩ <;> rcases hz with hz | ⟨hz,m,rfl⟩
  · exact Or.inl (add_pos hy hz)
  · exact Or.inl (by rwa [hz,add_zero])
  · exact Or.inl (by rwa [hy,zero_add])
  exact Or.inr ⟨by rw [hy,hz,add_zero],n+m,(add_smul n m b.val).symm⟩

theorem reflected_positive_projected {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) (hs : BorelSigns D)
    (hr : ReducedSimpleRays D) {x : Weight r}
    (hx : BorelWeight D x) (hn : ¬ SimpleWeight D.target D.borel x)
    (b : SimpleIndex D) {a : Weight r} (hc : CorootOf D.target b.val a) :
    BorelWeight D (x - pairing x a • b.val) := by
  obtain ⟨l,hb,hl⟩ := projected_separator hm hh hs b
  have hp : 0 < l x := by
    rcases projected_ray_or_positive hh hb hl hx with h | ⟨_,n,rfl⟩
    · exact h
    rw [hr b n hx,one_smul] at hn
    exact (hn b.property).elim
  rcases hs _ (rootFlip_inside hm b hc (borel_is_root hx)) with h | h
  · exact h
  change BorelWeight D (-(x - pairing x a • b.val)) at h
  have k : 0 ≤ l (-(x - pairing x a • b.val)) :=
    (projected_ray_or_positive hh hb hl h).elim (fun e => e.le) (fun e => e.1.ge)
  simp only [map_neg,map_sub,map_zsmul,hb,smul_zero,sub_zero,neg_nonneg] at k
  exact (hp.not_ge k).elim

variable {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) (hs : BorelSigns D)
    (hr : ReducedSimpleRays D)

include hm hh hs hr in
theorem projected_positive_step {x : Weight r} (hx : BorelWeight D x)
    (hn : ¬ SimpleWeight D.target D.borel x) :
    ∃ (b : SimpleIndex D) (a : Weight r), CorootOf D.target b.val a ∧
      heightLt H (x - pairing x a • b.val) x := by
  obtain ⟨b,a,hc,hp⟩ := positive_coroot hm hh hx
  refine ⟨b,a,hc,?_⟩
  have h := hh _ (reflected_positive_projected hm hh hs hr hx hn b hc)
  unfold heightLt
  rw [abs_of_pos h,abs_of_pos (hh _ hx),map_sub,map_zsmul,smul_eq_mul]
  exact sub_lt_self _ (mul_pos hp (hh _ b.property.1))

include hm hh hs hr in
theorem projected_height_descent : ReflectionDescent D (heightLt H) := by
  intro x hx hn hk
  rcases hs x hx with h | h
  · exact projected_positive_step hm hh hs hr h hn
  obtain ⟨b,a,hc,hlt⟩ := projected_positive_step hm hh hs hr h hk
  refine ⟨b,a,hc,?_⟩
  change |H (rootFlip b.val a (-x))| < |H (-x)| at hlt
  rw [map_neg,map_neg,map_neg,abs_neg,abs_neg] at hlt
  exact hlt

include hm hh hs hr in
theorem orbit_of_projected_height : SimpleOrbitCover D :=
  orbit_of_reflections _ (projected_height_descent hm hh hs hr) hm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceProjectedDescent


section SourceOrbitOfBorel
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem metric_reduced {C : PinnedAction D} (hm : ∃ V, MetricExists C V) :
    ReducedSimpleRays D :=
  reduced_of_lowered Conjectures.GeneralizedRamanujan.LoweredPrimitiveVanishing hm

theorem orbit_of_borel {C : PinnedAction D} (hm : ∃ V, MetricExists C V)
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) (hs : BorelSigns D) :
    SimpleOrbitCover D :=
  orbit_of_projected_height hm hh hs (metric_reduced hm)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOrbitOfBorel


section SourceRankOneNotSolvable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



theorem rank_one_not_solvable (φ : RankOne →* GLPoints m ℂ) (hu : RootMap T (neutral B) b u)
    (he : ∀ z, φ (elementary z) = u z) (L : Subgroup (GLPoints m ℂ)) (hl : Group.IsSolvable L)
    (hr : φ.range ≤ L) : False := by
  have ht : Group.IsPerfect RankOne :=
    ⟨SL2.commutator_eq_top (a := (2 : ℂ)) (by norm_num) (by norm_num)⟩
  have hp : Group.IsPerfect φ.range := Group.IsPerfect.range φ
  have hs : Group.IsSolvable φ.range :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hr)
  have hn : Nontrivial φ.range := by
    refine ⟨⟨φ (elementary 1),_,rfl⟩,⟨φ (elementary 0),_,rfl⟩,?_⟩
    intro h
    have e : φ (elementary 1) = φ (elementary 0) := congrArg Subtype.val h
    rw [he,he] at e
    obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    exact one_ne_zero (α := ℂ) (by rw [← hp 1,e,hp])
  exact Group.IsPerfect.not_isSolvable _ hs

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneNotSolvable


section SourceTripleIntegrate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



open scoped Matrix.Norms.Operator

theorem triple_integrate (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    {a : ℂ} (hs : IsSl2Triple ⁅velocity u,a • velocity v⁆ (velocity u) (a • velocity v)) :
    ∃ φ : RankOne →* GLPoints m ℂ, (∀ z, φ (elementary z) = u z) ∧
      ∀ z, φ (negative z) = v (a*z) := by
  let E := velocity u
  let F' := a • velocity v
  let H := E*F' - F'*E
  have hd : HasDerivAt (fun z : ℂ => (v (a*z)).val) F' 0 := by
    have e : HasDerivAt (fun z => (v z).val) (velocity v) (a*0) := by
      rw [mul_zero]; exact velocity_deriv hv
    simpa only [Function.comp_def,mul_one] using!
      e.scomp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_mul a)
  have hx : H * E - E * H = (2 : ℂ) • E := by
    simpa only [LieRing.of_associative_ring_bracket] using hs.lie_h_e_smul ℂ
  have hy : H * F' - F' * H = -(2 : ℂ) • F' := by
    rw [neg_smul]
    simpa only [LieRing.of_associative_ring_bracket,two_smul] using hs.lie_h_f_nsmul
  exact Conjectures.GeneralizedRamanujan.PairedRootIntegration m u (fun z => v (a*z)) E H F'
    hu.2.1 (by simp [hv.2.1]) hu.2.2.1 (fun x y => by rw [mul_add,hv.2.2.1])
    (velocity_deriv hu) hd (by unfold H; abel) (by rw [← hx]; abel)
    (by rw [neg_smul] at hy; rw [← neg_eq_iff_eq_neg.mpr hy]; abel)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTripleIntegrate


section SourceNoOppositeSolvable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



def SupportsTriple (T : TorusChart r (neutral B)) (b : Weight r) (u : ℂ → GLPoints m ℂ) :=
  ∃ (v : ℂ → GLPoints m ℂ) (a : ℂ), RootMap T (neutral B) (-b) v ∧
    IsSl2Triple ⁅velocity u, a • velocity v⁆ (velocity u) (a • velocity v)

theorem triple_scale (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) {a : ℂ}
    (hs : IsSl2Triple ⁅velocity u,a • velocity v⁆ (velocity u) (a • velocity v)) :
    ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u := by
  obtain ⟨d,hd⟩ := root_bracket_line hu hv
  refine ⟨d,?_,hd⟩
  intro he
  have h := hs.lie_h_e_smul ℂ
  rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket,hd,he,zero_smul,smul_zero] at h
  exact smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (velocity_nonzero hu) h.symm

theorem no_opposite_in_solvable (L : Subgroup (GLPoints m ℂ)) (hl : Group.IsSolvable L)
    (hL : L ≤ neutral B) (h : RootMap T L b u)
    (ht : SupportsTriple T b u) : ¬ Positive T L (-b) := by
  obtain ⟨v,a,hv,hs⟩ := ht
  rintro ⟨w,hw⟩
  have hu : RootMap T (neutral B) b u :=
    ⟨h.1,h.2.1,h.2.2.1,fun z => hL (h.2.2.2.1 z),h.2.2.2.2⟩
  have hw' : RootMap T (neutral B) (-b) w :=
    ⟨hw.1,hw.2.1,hw.2.2.1,fun z => hL (hw.2.2.2.1 z),hw.2.2.2.2⟩
  obtain ⟨c,hc⟩ := scale_unique_velocity community_criterion hu hv hw' (triple_scale hu hv hs)
  have e := line_unique hv hw' _ hc
  obtain ⟨φ,he,hf⟩ := triple_integrate hu hv hs
  apply rank_one_not_solvable φ hu he L hl
  apply pair_range φ he hf L h.2.2.2.1
  intro z
  have hz := hw.2.2.2.1 ((c⁻¹ : ℂˣ).val * (a*z))
  rw [e,← mul_assoc,Units.mul_inv,one_mul] at hz
  exact hz

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNoOppositeSolvable


section SourceEntryFraction
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



open MvPolynomial
def genericEntries (m : ℕ) : Matrix (Fin m) (Fin m) (MatrixTest (Fin m → ℂ)) :=
  Matrix.of fun i j => X ((deltaSlot (true,i,j)).comp Matrix.toLinAlgEquiv'.symm.toLinearMap)

def matrixEval (g : GLPoints m ℂ) : MatrixTest (Fin m → ℂ) →+* ℂ :=
  eval (fun l => l (lin g.val))

theorem genericEntries_eval (g : GLPoints m ℂ) :
    (matrixEval g).mapMatrix (genericEntries m) = g.val := by
  ext i j
  change eval _ (X _) = _
  rw [eval_X]
  change (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' _)) i j = _
  rw [AlgEquiv.symm_apply_apply]

theorem entry_fraction (i : MatrixSlot m) :
    ∃ p q : MatrixTest (Fin m → ℂ), ∀ g : GLPoints m ℂ, matrixEval g q ≠ 0 ∧
      matrixEval g p = matrixEval g q * entriesInv g i := by
  rcases i with ⟨b,i,j⟩
  cases b
  · refine ⟨(genericEntries m).adjugate i j,(genericEntries m).det,fun g => ?_⟩
    have h : matrixEval g (genericEntries m).det = g.val.det := by
      rw [RingHom.map_det,genericEntries_eval]
    rw [h]
    have k : (matrixEval g).mapMatrix (genericEntries m).adjugate = g.val.adjugate := by
      rw [RingHom.map_adjugate,genericEntries_eval]
    refine ⟨(g.isUnit.map Matrix.detMonoidHom).ne_zero,?_⟩
    have e : g.val.adjugate = g.val.det • (g⁻¹).val := by
      rw [← one_mul g.val.adjugate,← Units.inv_mul g,mul_assoc,Matrix.mul_adjugate,
        mul_smul_comm,mul_one]
    exact congrArg (fun M : Square m => M i j) (k.trans e)
  · refine ⟨genericEntries m i j,1,fun g => ?_⟩
    rw [map_one,one_mul]
    exact ⟨one_ne_zero,congrArg (fun M : Square m => M i j) (genericEntries_eval g)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceEntryFraction


section SourceEndGroupClosed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



open MvPolynomial
theorem regular_fraction (p : Reg m ℂ) :
    ∃ q d : MatrixTest (Fin m → ℂ), ∀ g : GLPoints m ℂ, matrixEval g d ≠ 0 ∧
      matrixEval g q = matrixEval g d * eval (entriesInv g) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a,1,fun g => ?_⟩
    simp [matrixEval]
  | add p q hp hq =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,d,k⟩ := hq
    refine ⟨a*d+b*c,b*d,fun g => ?_⟩
    simp only [map_add,map_mul,(h g).2,(k g).2]
    exact ⟨mul_ne_zero (h g).1 (k g).1,by ring⟩
  | mul_X p i hp =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,d,k⟩ := entry_fraction i
    refine ⟨a*c,b*d,fun g => ?_⟩
    simp only [map_mul,eval_X,(h g).2,(k g).2]
    exact ⟨mul_ne_zero (h g).1 (k g).1,by ring⟩

def endGroup (L : Subgroup (GLPoints m ℂ)) := L.map (asGL m).toMonoidHom

theorem endGroup_closed {L : Subgroup (GLPoints m ℂ)} (hc : ZClosed L) :
    RelativelyClosed (endGroup L) := by
  intro y hy
  obtain ⟨g,rfl⟩ := (asGL m).surjective y
  refine ⟨g,hc g ?_,rfl⟩
  intro p hp
  obtain ⟨q,d,h⟩ := regular_fraction p
  have hv : Vanishes (endGroup L) q := by
    rintro _ ⟨x,hx,rfl⟩
    change matrixEval x q = 0
    rw [(h x).2,hp x hx,mul_zero]
  have he : matrixEval g q = 0 := hy q hv
  rw [(h g).2] at he
  exact (mul_eq_zero.mp he).resolve_left (h g).1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceEndGroupClosed


section SourceBracketPositive
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



variable {L : Subgroup (GLPoints m ℂ)}
open scoped Matrix.Norms.Operator
theorem endGroup_root_tangent (hu : RootMap T L b u) :
    Tangent (endGroup L) (lin (velocity u)) := by
  apply UniCurve.velocity_tangent (fun z => asGL m (u z)) (fun z => show asGL m (u z) ∈ endGroup L from ⟨_,hu.2.2.2.1 z,rfl⟩)
  · rw [hu.2.1,map_one]; rfl
  intro l
  let f : Square m →ₗ[ℂ] ℂ := l.comp Matrix.toLinAlgEquiv'.toLinearMap
  let g : Square m →L[ℂ] ℂ := ⟨f,f.continuous_of_finiteDimensional⟩
  exact g.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (velocity_deriv hu)

theorem root_enlarge {L' : Subgroup (GLPoints m ℂ)} (hl : L ≤ L')
    (hu : RootMap T L b u) : RootMap T L' b u :=
  ⟨hu.1,hu.2.1,hu.2.2.1,fun z => hl (hu.2.2.2.1 z),hu.2.2.2.2⟩

theorem bracket_positive (hc : ZClosed L) (hl : L ≤ neutral B)
    {a : Weight r} (hu : RootMap T L b u) (hv : RootMap T L a v)
    (hne : b+a ≠ 0) (hn : ¬ Commute (velocity u) (velocity v)) :
    Positive T L (b+a) := by
  let X := ⁅velocity u,velocity v⁆
  have hx : X ≠ 0 := sub_ne_zero.mpr hn
  have h := ((root_direction (root_enlarge hl hu)).bracket
    (root_direction (root_enlarge hl hv))).to_root hx hne
  refine ⟨expMatrix X,h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
  have ht : Tangent (endGroup L) (lin X) := by
    unfold X lin
    rw [LieRing.of_associative_ring_bracket,map_sub,map_mul,map_mul]
    exact Conjectures.GeneralizedRamanujan.TangentCommutator _ _ _ _
      (endGroup_root_tangent hu) (endGroup_root_tangent hv)
  intro z
  obtain ⟨g,hg,he⟩ := exponential_mem (endGroup_closed hc) ht z
  have e : g = expMatrix X z := (asGL m).injective (by
    rw [expMatrix,MulEquiv.apply_symm_apply]; exact he)
  exact e ▸ hg

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceBracketPositive


section SourceTorusEigenDerivative
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



variable {Y : Square m} {t : ℂ → SplitPoints r ℂ}

theorem torus_eigen_derivative (ht : ∀ z, asGL m (T.t (t z)) = exponentialUnit (lin Y) z)
    (hu : RootMap T (neutral B) b u) (d : ℂ) (hd : ⁅Y,velocity u⁆ = d • velocity u) :
    (wtEval b (t 0) : ℂ) = 1 ∧ HasDerivAt (fun z => (wtEval b (t z) : ℂ)) d 0 := by
  have h0 : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
  have ht0 : t 0 = 1 := T.injective ((asGL m).injective (by rw [ht,h0,map_one,map_one]))
  refine ⟨by simp [ht0,wtEval],?_⟩
  let U := lin (velocity u)
  have hn : U ≠ 0 := (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr (velocity_nonzero hu)
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ U).mp hn)
  have he : lin Y * U - U * lin Y = d • U := by
    simpa only [LieRing.of_associative_ring_bracket,map_sub,map_mul,map_smul] using
      congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) hd
  have k := ((conjugation_velocity (lin Y) U) l).div_const (l U)
  have e (z) : conjMap (exponentialUnit (lin Y) z) U = (wtEval b (t z) : ℂ) • U := by
    rw [← ht]; exact lin_weight hu _
  simpa only [he,e,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hl] using k

theorem torus_eigen_exists (ht : ∀ z, asGL m (T.t (t z)) = exponentialUnit (lin Y) z)
    (hu : RootMap T (neutral B) b u) :
    ∃ d : ℂ, ⁅Y,velocity u⁆ = d • velocity u := by
  obtain ⟨d,hd⟩ := tangent_preserves_line (lin Y) (lin (velocity u))
    (fun z => ⟨(wtEval b (t z) : ℂ),by rw [← ht]; exact lin_weight hu _⟩)
  refine ⟨d,Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [LieRing.of_associative_ring_bracket,map_sub,map_mul,map_mul,map_smul]
  exact hd

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusEigenDerivative


section SourceCommutingSlopes
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



theorem zero_direction_curve {Y : Square m} (hy : direction T 0 Y) :
    ∃ t : ℂ → SplitPoints r ℂ, ∀ z, asGL m (T.t (t z)) = exponentialUnit (lin Y) z := by
  have hc (t) : Commute (asGL m (T.t t)).val (lin Y) := by
    have k := hy.2 t
    simp [wtEval] at k
    have e := congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) k
    rw [map_mul,map_mul] at e
    exact e
  choose t ht using exp_in_torus hy.1 hc
  exact ⟨t,ht⟩

def rootSlope (t : ℂ → SplitPoints r ℂ) (x : Weight r) (n : ℕ) :=
  (wtEval x (t 0) : ℂ) = 1 ∧ HasDerivAt (fun z => (wtEval x (t z) : ℂ)) (n : ℂ) 0

theorem commuting_slopes (hu : RootMap T (neutral B) b u) (ht : SupportsTriple T b u) :
    ∃ t : ℂ → SplitPoints r ℂ, rootSlope t b 2 ∧
      ∀ {x : Weight r} {w : ℂ → GLPoints m ℂ}, RootMap T (neutral B) x w →
        Commute (velocity u) (velocity w) → ∃ n, rootSlope t x n := by
  obtain ⟨v,a,hv,hs⟩ := ht
  have hy := (root_direction hu).bracket ((root_direction hv).scale a)
  rw [add_neg_cancel] at hy
  obtain ⟨t,he⟩ := zero_direction_curve hy
  refine ⟨t,?_,?_⟩
  · exact torus_eigen_derivative he hu _ (by rw [Nat.cast_ofNat]; exact hs.lie_h_e_smul ℂ)
  intro x w hw hc
  obtain ⟨d,hd⟩ := torus_eigen_exists he hw
  have hp : hs.HasPrimitiveVectorWith (velocity w) d :=
    ⟨velocity_nonzero hw,hd,by rw [LieRing.of_associative_ring_bracket,hc.eq,sub_self]⟩
  obtain ⟨n,rfl⟩ := hp.exists_nat
  exact ⟨n,torus_eigen_derivative he hw _ hd⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCommutingSlopes


section SourceIsolatedSum
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def BorelTriples (D : BasedDual G B r) :=
  ∀ x, BorelWeight D x → ∃ u, RootMap D.target D.borel x u ∧ SupportsTriple D.target x u

theorem rootSlope.add {x y : Weight r} {t : ℂ → SplitPoints r ℂ} {i j : ℕ}
    (hx : rootSlope t x i) (hy : rootSlope t y j) : rootSlope t (x+y) (i+j) := by
  have e (s : SplitPoints r ℂ) : wtEval (x+y) s = wtEval x s * wtEval y s := by
    simp [wtEval,_root_.zpow_add,Finset.prod_mul_distrib]
  unfold rootSlope
  simp only [e,Units.val_mul,hx.1,hy.1,one_mul,Nat.cast_add,true_and]
  simpa only [hx.1,hy.1,one_mul,mul_one] using! hx.2.mul hy.2

theorem rootSlope.sum {t : ℂ → SplitPoints r ℂ} (l : List (Weight r))
    (h : ∀ x ∈ l, ∃ n, rootSlope t x n) : ∃ n, rootSlope t l.sum n := by
  induction l with
  | nil =>
    refine ⟨0,by simp [rootSlope,wtEval]; exact hasDerivAt_const _ _⟩
  | cons x l ih =>
    obtain ⟨i,hi⟩ := h x (by simp)
    obtain ⟨j,hj⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨i+j,by rw [List.sum_cons]; exact hi.add hj⟩

theorem isolated_sum_ne_zero (ht : BorelTriples D) {x : Weight r} (hx : BorelWeight D x)
    (l : List (Weight r)) (hl : ∀ y ∈ l, BorelWeight D y)
    (hn : ∀ y ∈ l, ¬ BorelWeight D (x+y)) : x+l.sum ≠ 0 := by
  obtain ⟨u,hu,hs⟩ := ht x hx
  obtain ⟨t,hx',he⟩ := commuting_slopes (root_enlarge D.definedBorel.1 hu) hs
  have ho := no_opposite_in_solvable D.borel D.definedBorel.2.2.2.1 D.definedBorel.1 hu hs
  have h (y) (hy : y ∈ l) : ∃ n, rootSlope t y n := by
    obtain ⟨v,hv⟩ := hl y hy
    apply he (root_enlarge D.definedBorel.1 hv)
    by_contra hc
    have hne : x+y ≠ 0 := fun e => ho ((eq_neg_of_add_eq_zero_right e) ▸ hl y hy)
    exact hn y hy (bracket_positive D.definedBorel.2.1 D.definedBorel.1 hu hv hne hc)
  obtain ⟨n,hns⟩ := rootSlope.sum l h
  intro e
  have k := (hx'.add hns).2
  rw [e,show (fun z => (wtEval (0 : Weight r) (t z) : ℂ)) = fun _ => 1 by
    funext; simp [wtEval]] at k
  have p := k.unique (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  exact (Nat.cast_ne_zero.mpr (by omega : 2+n ≠ 0)) p

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceIsolatedSum


section SourcePositiveCone
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem positive_list_nonzero (ht : BorelTriples D) (l : List (Weight r))
    (hne : l ≠ []) (hl : ∀ y ∈ l, BorelWeight D y) : l.sum ≠ 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    cases l with
    | nil => exact (hne rfl).elim
    | cons x l =>
      rw [List.sum_cons]
      have hx := hl x (by simp)
      by_cases h : ∃ y ∈ l, BorelWeight D (x+y)
      · obtain ⟨y,hy,hxy⟩ := h
        obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hy
        have e : x + (s ++ y :: t).sum = ((x+y) :: (s ++ t)).sum := by
          rw [List.sum_append,List.sum_cons,List.sum_cons,List.sum_append]
          abel
        rw [e]
        apply ih _ _ (List.cons_ne_nil _ _)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hxy
          apply hl
          simp only [List.mem_cons,List.mem_append] at hz ⊢
          tauto
        change ((x+y) :: (s ++ t)).length < (x :: (s ++ y :: t)).length
        simp
      push Not at h
      exact isolated_sum_ne_zero ht hx l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h

def positiveCone (D : BasedDual G B r) (x : Weight r) :=
  ∃ l : List (Weight r), l ≠ [] ∧ (∀ y ∈ l, BorelWeight D y) ∧ l.sum = x

theorem positiveCone.add {x y : Weight r} (hx : positiveCone D x) (hy : positiveCone D y) :
    positiveCone D (x+y) := by
  obtain ⟨s,hs,h,rfl⟩ := hx
  obtain ⟨t,_,k,rfl⟩ := hy
  exact ⟨s++t,by simp [hs],fun z hz => (List.mem_append.mp hz).elim (h z) (k z),
    List.sum_append⟩

theorem positiveCone.nonzero (ht : BorelTriples D) {x : Weight r} (hx : positiveCone D x) :
    x ≠ 0 := by
  obtain ⟨s,hs,h,rfl⟩ := hx
  exact positive_list_nonzero ht s hs h

theorem BorelWeight.cone {x : Weight r} (hx : BorelWeight D x) : positiveCone D x :=
  ⟨[x],by simp,by simpa using hx,by simp⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePositiveCone


section SourceTraceWeights
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



theorem tangent_to_lie {Y : Square m} (h : Tangent B.J (lin Y)) :
    Y ∈ lieSpace (neutral B) := by
  apply curve_lie _ (expMatrix Y) _ _ _ _ (expMatrix_deriv Y)
  · intro z
    change asGL m (expMatrix Y z) ∈ B.J
    rw [expMatrix,MulEquiv.apply_symm_apply]
    exact exponential_mem B.closed h z
  · have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
    rw [expMatrix,e,map_one]
  · intro z
    rw [expMatrix,expMatrix,← map_inv]
    exact congrArg (asGL m).symm (Units.ext rfl)

def rootTrace (X Y : Square m) := LinearMap.trace ℂ _ (lin X * lin Y)

theorem rootTrace_conj (g : GLPoints m ℂ) (X Y : Square m) :
    rootTrace (actMatrix g X) (actMatrix g Y) = rootTrace X Y := by
  unfold rootTrace lin
  rw [← map_mul,← map_mul,show actMatrix g X * actMatrix g Y = actMatrix g (X*Y) by
    simp only [actMatrix,mul_assoc]; rw [← mul_assoc (g⁻¹).val g.val,Units.inv_mul,one_mul]]
  rw [actMatrix,map_mul Matrix.toLinAlgEquiv',map_mul Matrix.toLinAlgEquiv',LinearMap.trace_mul_comm ℂ _ (Matrix.toLinAlgEquiv' (g⁻¹).val),
    ← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

theorem trace_weights {x y : Weight r} {X Y : Square m}
    (hx : ∀ t, actMatrix (T.t t) X = (wtEval x t : ℂ) • X)
    (hy : ∀ t, actMatrix (T.t t) Y = (wtEval y t : ℂ) • Y)
    (h : rootTrace X Y ≠ 0) : y = -x := by
  by_contra he
  have hn : x+y ≠ 0 := fun e => he (eq_neg_of_add_eq_zero_right e)
  obtain ⟨t,ht⟩ := weight_onto hn (Units.mk0 (2 : ℂ) (by norm_num))
  have eq : (wtEval x t : ℂ) * (wtEval y t : ℂ) = 2 := by
    rw [← Units.val_mul,← show wtEval (x+y) t = wtEval x t * wtEval y t by
      simp [wtEval,_root_.zpow_add,Finset.prod_mul_distrib],ht]; rfl
  have k := rootTrace_conj (T.t t) X Y
  rw [hx,hy] at k
  unfold rootTrace lin at k
  rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,eq,map_smul,two_smul] at k
  exact h (add_left_cancel (k.trans (add_zero _).symm))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceWeights


section SourceTraceToTriple
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing



theorem trace_to_triple (hu : RootMap T (neutral B) b u)
    {Y : Square m} (hy : Y ∈ lieSpace (neutral B)) (h : rootTrace (velocity u) Y ≠ 0) :
    SupportsTriple T b u := by
  let A := orbitExpansion T Y
  have hex : ∃ y ∈ A.support, rootTrace (velocity u) (A.coeff y) ≠ 0 := by
    by_contra! e
    apply h
    rw [A.total]
    unfold rootTrace lin
    rw [map_sum,Finset.mul_sum,map_sum]
    exact Finset.sum_eq_zero e
  obtain ⟨y,hys,he⟩ := hex
  have eq := trace_weights (T := T) (x := b) (velocity_weight hu) (fun t => A.eigen t y hys) he
  subst y
  have hn : A.coeff (-b) ≠ 0 := by
    intro hz
    apply he
    simp [rootTrace,lin,hz]
  have hv := nonzero_weight_root (A.in_lie hy _ hys) hn _ (neg_ne_zero.mpr hu.1)
    (fun t => A.eigen t _ hys)
  have ht := root_trace_scale hu hv (by rw [exp_velocity]; exact he)
  obtain ⟨a,hsl,_⟩ := root_sl2 hu hv ht
  exact ⟨_,a,hv,hsl⟩

theorem faithful_triple (ht : TangentTraceFaithful B.J) (hu : RootMap T (neutral B) b u) :
    SupportsTriple T b u := by
  have hn : lin (velocity u) ≠ 0 :=
    (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr (velocity_nonzero hu)
  by_contra h
  apply hn (ht _ (root_tangent hu) ?_)
  intro Y hy
  obtain ⟨Z,rfl⟩ := Matrix.toLinAlgEquiv'.surjective Y
  by_contra he
  exact h (trace_to_triple hu (tangent_to_lie hy) he)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceToTriple


section SourceHeightOfTriples
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def IntegralSeparation : Prop :=
  ∀ (r : ℕ) (S : Finset (Fin r → ℤ)),
    (∀ l : List (Fin r → ℤ), l ≠ [] → (∀ x ∈ l, x ∈ S) → l.sum ≠ 0) →
    ∃ H : (Fin r → ℤ) →+ ℤ, ∀ x ∈ S, 0 < H x

theorem height_of_triples (sep : IntegralSeparation) (ht : BorelTriples D) :
    ∃ H : Weight r →+ ℤ, PositiveHeight D H := by
  classical
  have hf : {x | BorelWeight D x}.Finite :=
    (finite_rootWeights D).subset fun _ h => borel_is_root h
  obtain ⟨H,hh⟩ := sep r hf.toFinset (fun l hn hl =>
    positive_list_nonzero ht l hn fun x hx => hf.mem_toFinset.mp (hl x hx))
  exact ⟨H,fun x hx => hh x (hf.mem_toFinset.mpr hx)⟩

theorem faithful_borel_triples (D : BasedDual G B r) (ht : TangentTraceFaithful B.J) :
    BorelTriples D := by
  rintro b ⟨u,hu⟩
  exact ⟨u,hu,faithful_triple ht (root_enlarge D.definedBorel.1 hu)⟩

theorem orbit_of_trace (sep : IntegralSeparation) {C : PinnedAction D}
    (hm : ∃ V, MetricExists C V) (ht : TangentTraceFaithful B.J) (hs : BorelSigns D) :
    SimpleOrbitCover D := by
  obtain ⟨H,hh⟩ := height_of_triples sep (faithful_borel_triples D ht)
  exact orbit_of_borel hm hh hs

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceHeightOfTriples


section SourceTraceZeroSolvable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration LinearMap LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem trace_zero_solvable (L : LieSubalgebra ℂ (Module.End ℂ V))
    (ht : LieModule.traceForm ℂ L V = 0) : LieAlgebra.IsSolvable L := by
  let I := derivedSeries ℂ L 1
  have hn : LieModule.IsNilpotent I V := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero ht
  have hi : LieRing.IsNilpotent I := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
    intro x
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (I : LieSubalgebra ℂ L)
    apply LieAlgebra.isNilpotent_ad_of_isNilpotent
    exact (LieModule.isNilpotent_iff_forall' (R := ℂ)).mp hn x
  obtain ⟨k,hk⟩ := LieAlgebra.IsSolvable.solvable ℂ I
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  apply LieAlgebra.IsSolvable.mk (R := ℂ) (k := k+1)
  change derivedSeriesOfIdeal ℂ L (k+1) ⊤ = ⊥
  rw [derivedSeriesOfIdeal_add]
  exact hk

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceZeroSolvable


section SourceTraceKernel
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration LinearMap LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

variable (J : Subgroup (Module.End ℂ V)ˣ)

def tangentSpace : Submodule ℂ (Module.End ℂ V) :=
  (Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J).choose

omit [Module.Finite ℂ V] in
theorem tangentSpace_spec (X : Module.End ℂ V) : X ∈ tangentSpace J ↔ Tangent J X :=
  (Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J).choose_spec X

def traceKernel : LieSubalgebra ℂ (Module.End ℂ V) where
  carrier := {X | Tangent J X ∧ ∀ Y, Tangent J Y → trace ℂ V (X*Y) = 0}
  zero_mem' := ⟨(tangentSpace_spec J _).mp (Submodule.zero_mem _),fun _ _ => by simp⟩
  add_mem' := by
    rintro X Y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨(tangentSpace_spec J _).mp ((tangentSpace J).add_mem
      ((tangentSpace_spec J _).mpr hx) ((tangentSpace_spec J _).mpr hy)),?_⟩
    intro Z hz
    rw [add_mul,map_add,ex Z hz,ey Z hz,add_zero]
  smul_mem' := by
    rintro c X ⟨hx,ex⟩
    refine ⟨(tangentSpace_spec J _).mp ((tangentSpace J).smul_mem c
      ((tangentSpace_spec J _).mpr hx)),?_⟩
    intro Z hz
    rw [smul_mul_assoc,map_smul,ex Z hz,smul_zero]
  lie_mem' := by
    rintro X Y ⟨hx,ex⟩ ⟨hy,_⟩
    refine ⟨Conjectures.GeneralizedRamanujan.TangentCommutator _ J X Y hx hy,?_⟩
    intro Z hz
    have e := ex _ (Conjectures.GeneralizedRamanujan.TangentCommutator _ J Y Z hy hz)
    rw [mul_sub,map_sub] at e
    rw [LieRing.of_associative_ring_bracket,sub_mul,map_sub,mul_assoc,mul_assoc,
      trace_mul_comm ℂ Y,mul_assoc]
    exact e

theorem traceKernel_solvable : LieAlgebra.IsSolvable (traceKernel J) := by
  apply trace_zero_solvable
  ext X Y
  exact X.property.2 _ Y.property.1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceKernel
