
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Length

/-! Minimal representatives and parabolic intersections. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace Weyl
variable {S W : Type*} [Group W] (A : Weyl S W)
variable {I J : Finset S} {x a : W}

def Min (J : Finset S) (x : W) : Prop := ∀ j ∈ J, A.len x < A.len (A.s j * x)

def Rep (J I : Finset S) (x : W) : Prop := A.Min J x ∧ A.Min I x⁻¹

lemma right_iff : A.Min I x⁻¹ ↔ ∀ i ∈ I, A.len x < A.len (x*A.s i) := by
  simp only [Min, ← A.inv (x * _), mul_inv_rev, A.sinv, A.inv x]

lemma propagate (h : a ∈ A.par J) (i : S) (hx : A.len x < A.len (x*A.s i))
    (he : x * A.s i * x⁻¹ ∉ A.par J) : A.len (a*x) < A.len (a*x*A.s i) := by
  refine A.walk (P := fun a => A.len (a*x) < A.len (a*x*A.s i)) ?_ ?_ h
  · simpa
  intro j hj b hb ih
  have ne : A.s j * (b*x) ≠ b*x*A.s i := by
    intro e
    apply he
    have eq : x * A.s i * x⁻¹ = b⁻¹ * (A.s j * b) := by
      rw [← mul_assoc, mul_assoc b x] at e
      rw [← mul_left_inj x, inv_mul_cancel_right, mul_assoc b⁻¹, e, inv_mul_cancel_left]
    rw [eq]
    exact (A.par J).mul_mem ((A.par J).inv_mem hb) ((A.par J).mul_mem (A.gen hj) hb)
  rw [mul_assoc]
  have := A.rightExchange j i (b*x) ne
  have := A.rightStep (A.s j*(b*x)) i
  omega

lemma add (hm : A.Min J x) (ha : a ∈ A.par J) : A.len (a*x) = A.len a + A.len x := by
  induction x using (measure A.len).wf.induction generalizing a with
  | h x ih =>
    by_cases h : x = 1
    · simp [h,A.zero]
    obtain ⟨i,hi⟩ := A.rightDesc h
    let y := x*A.s i
    have e : y*A.s i = x := A.cancel' x i
    have hy : A.len y < A.len x := hi
    have m : A.Min J y := by
      intro j hj
      have := hm j hj
      have := A.rightStep (A.s j*x) i
      unfold y
      rw [← mul_assoc]
      omega
    have ne : y*A.s i*y⁻¹ ∉ A.par J := by
      intro hg
      have l := ih y hy m hg
      rw [e, inv_mul_cancel_right] at l
      have := A.rightStep y i
      rw [e] at this
      rw [e] at hg
      obtain ⟨j,hj,eq⟩ := A.length_one hg (by omega)
      have := hm j hj
      rw [eq, show x * y⁻¹ * x = y by
        calc
          _ = y * A.s i * y⁻¹ * (y*A.s i) := by rw [e]
          _ = y := by simp [mul_assoc,A.square]] at this
      omega
    have l := A.propagate ha i (x := y) (by rwa [e]) ne
    have l' := ih y hy m ha
    have h₁ := A.rightStep (a*y) i
    have h₂ := A.rightStep y i
    rw [mul_assoc, e] at l h₁
    rw [e] at h₂
    omega

lemma add_right (hm : A.Min I x⁻¹) (ha : a ∈ A.par I) :
    A.len (x*a) = A.len x + A.len a := by
  rw [← A.inv (x*a), mul_inv_rev, A.add hm ((A.par I).inv_mem ha), A.inv, A.inv, add_comm]

lemma factor (I : Finset S) (x : W) :
    ∃ u v, A.Min I u⁻¹ ∧ v ∈ A.par I ∧ x = u*v := by
  induction x using (measure A.len).wf.induction with
  | h x ih =>
    by_cases m : A.Min I x⁻¹
    · exact ⟨x,1,m,(A.par I).one_mem,(mul_one x).symm⟩
    rw [A.right_iff] at m
    push Not at m
    obtain ⟨i,hi,h⟩ := m
    have := A.rightStep x i
    obtain ⟨u,v,hu,hv,e⟩ := ih (x*A.s i) (show A.len (x*A.s i) < A.len x by omega)
    exact ⟨u,v*A.s i,hu,(A.par I).mul_mem hv (A.gen hi),by rw [← mul_assoc, ← e, A.cancel']⟩

open Classical in
/-- The simple indices in J which are conjugates of I. -/
def cut (x : W) (J I : Finset S) : Finset S :=
  J.filter fun j => ∃ i ∈ I, A.s j * x = x * A.s i

@[simp] lemma mem_cut {j : S} :
    j ∈ A.cut x J I ↔ j ∈ J ∧ ∃ i ∈ I, A.s j*x = x*A.s i := by simp [cut]

lemma cut_sub (x : W) (J I : Finset S) : A.cut x J I ⊆ J :=
  fun _ h => (A.mem_cut.mp h).1

lemma par_mono (h : I ⊆ J) : A.par I ≤ A.par J :=
  Subgroup.closure_mono (Set.image_mono h)

lemma slide (h : a ∈ A.par (A.cut x J I)) : ∃ b ∈ A.par I, a*x = x*b := by
  refine A.walk (P := fun a => ∃ b ∈ A.par I, a*x = x*b) ?_ ?_ h
  · exact ⟨1,(A.par I).one_mem,by simp⟩
  intro j hj y _ ih
  obtain ⟨i,hi,he⟩ := (A.mem_cut.mp hj).2
  obtain ⟨b,hb,e⟩ := ih
  exact ⟨A.s i*b,(A.par I).mul_mem (A.gen hi) hb,by
    rw [mul_assoc, e, ← mul_assoc, he, mul_assoc]⟩

lemma strip (hx : A.Rep J I x) (ha : a ∈ A.par J)
    (hm : A.Min (A.cut x J I) a⁻¹) : A.Min I (a*x)⁻¹ := by
  rw [A.right_iff]
  intro i hi
  have lt := (A.right_iff.mp hx.2) i hi
  by_cases g : x*A.s i*x⁻¹ ∈ A.par J
  · have l := A.add hx.1 g
    rw [inv_mul_cancel_right] at l
    have := A.rightStep x i
    obtain ⟨j,hj,e⟩ := A.length_one g (by omega)
    have he : A.s j*x = x*A.s i := by rw [e,inv_mul_cancel_right]
    have h := A.right_iff.mp hm j (A.mem_cut.mpr ⟨hj,i,hi,he⟩)
    rw [mul_assoc, ← he, ← mul_assoc, A.add hx.1 ha,
      A.add hx.1 ((A.par J).mul_mem ha (A.gen hj))]
    omega
  exact A.propagate ha i lt g

lemma decompose (hx : A.Rep J I x) {y : W}
    (hy : y ∈ DoubleCoset.doubleCoset x (A.par J) (A.par I)) :
    ∃ u ∈ A.par J, ∃ v ∈ A.par I, A.Min (A.cut x J I) u⁻¹ ∧
      y = u*x*v ∧ A.len y = A.len u + A.len x + A.len v := by
  obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  obtain ⟨u,c,hu,hc,rfl⟩ := A.factor (A.cut x J I) a
  have h : u ∈ A.par J := by
    simpa using (A.par J).mul_mem ha ((A.par J).inv_mem (A.par_mono (A.cut_sub x J I) hc))
  obtain ⟨d,hd,e⟩ := A.slide hc
  have hv := (A.par I).mul_mem hd hb
  refine ⟨u,h,d*b,hv,hu,?_,?_⟩
  · rw [mul_assoc u c, e, mul_assoc, mul_assoc, mul_assoc]
  · rw [mul_assoc u c, e, ← mul_assoc u, mul_assoc (u*x),
      A.add_right (A.strip hx h hu) hv, A.add hx.1 h]

theorem minimal_iff : A.Rep J I x ↔
    ∀ y ∈ DoubleCoset.doubleCoset x (A.par J) (A.par I), A.len x ≤ A.len y := by
  constructor
  · intro hx y hy
    obtain ⟨_,_,_,_,_,_,l⟩ := A.decompose hx hy
    omega
  intro h
  refine ⟨fun j hj => ?_, A.right_iff.mpr (fun i hi => ?_)⟩
  · have := h _ (DoubleCoset.mem_doubleCoset.mpr
      ⟨_,A.gen hj,1,(A.par I).one_mem,(mul_one _).symm⟩)
    have := A.step j x
    omega
  · have := h _ (DoubleCoset.mem_doubleCoset.mpr
      ⟨1,(A.par J).one_mem,_,A.gen hi,by rw [one_mul]⟩ : x*A.s i ∈ _)
    have := A.rightStep x i
    omega

theorem unique {y : W} (hx : A.Rep J I x) (hy : A.Rep J I y)
    (h : y ∈ DoubleCoset.doubleCoset x (A.par J) (A.par I)) : y = x := by
  have h' := A.minimal_iff.mp hy
  rw [DoubleCoset.doubleCoset_eq_of_mem h] at h'
  have := h' x (DoubleCoset.mem_doubleCoset_self _ _ _)
  obtain ⟨u,_,v,_,_,e,l⟩ := A.decompose hx h
  simpa [A.eq_one (x := u) (by omega), A.eq_one (x := v) (by omega)] using e

theorem representative [Fintype W] (J I : Finset S) (z : W) :
    ∃ x ∈ DoubleCoset.doubleCoset z (A.par J) (A.par I), A.Rep J I x := by
  classical
  let d := DoubleCoset.doubleCoset z (A.par J) (A.par I)
  have hd : d.toFinset.Nonempty := ⟨z, Set.mem_toFinset.mpr (DoubleCoset.mem_doubleCoset_self _ _ _)⟩
  obtain ⟨x,hx,l⟩ := d.toFinset.exists_min_image A.len hd
  have h := Set.mem_toFinset.mp hx
  refine ⟨x,h,A.minimal_iff.mpr ?_⟩
  rw [DoubleCoset.doubleCoset_eq_of_mem h]
  exact fun y hy => l y (Set.mem_toFinset.mpr hy)

theorem intersection_iff (hx : A.Rep J I x) :
    a ∈ A.par (A.cut x J I) ↔ a ∈ A.par J ∧ x⁻¹*a*x ∈ A.par I := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := A.slide h
    exact ⟨A.par_mono (A.cut_sub x J I) h,by rw [mul_assoc,e,inv_mul_cancel_left]; exact hb⟩
  rintro ⟨ha,hb⟩
  obtain ⟨u,c,hu,hc,he⟩ := A.factor (A.cut x J I) a
  have h : u ∈ A.par J := by
    rw [he] at ha
    simpa using (A.par J).mul_mem ha ((A.par J).inv_mem (A.par_mono (A.cut_sub x J I) hc))
  obtain ⟨d,hd,e⟩ := A.slide hc
  have heq : u*x = x*((x⁻¹*a*x)*d⁻¹) := by
    rw [← mul_assoc x, ← mul_assoc x, mul_inv_cancel_left, he, mul_assoc u, e,
      ← mul_assoc u, mul_inv_cancel_right]
  have hv := (A.par I).mul_mem hb ((A.par I).inv_mem hd)
  have l := A.add_right (A.strip hx h hu) ((A.par I).inv_mem hv)
  rw [heq, mul_inv_cancel_right, ← heq, A.add hx.1 h] at l
  rwa [he,A.eq_one (x := u) (by omega),one_mul]

/-- Kilmoyer's intersection formula as an equality of subgroups. -/
theorem kilmoyer (hx : A.Rep J I x) :
    A.par J ⊓ (A.par I).map (MulAut.conj x).toMonoidHom = A.par (A.cut x J I) := by
  ext a
  rw [A.intersection_iff hx, Subgroup.mem_inf, Subgroup.mem_map]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨_,h,?_⟩⟩
  · rintro ⟨b,hb,rfl⟩
    simpa [MulAut.conj_apply, mul_assoc]
  · simp [MulAut.conj_apply, mul_assoc]

end Weyl
end LFInfra.AubertZelevinsky
