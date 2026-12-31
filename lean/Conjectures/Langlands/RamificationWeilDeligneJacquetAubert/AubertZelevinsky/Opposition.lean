
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.ParabolicWeyl

/-! Opposition and the unique surviving chamber. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace Weyl
open Finset
variable {S W : Type*} [Group W] (A : Weyl S W)
variable {I J : Finset S} {x : W}

lemma triangle (a b : W) : A.len (a*b) ≤ A.len a + A.len b := by
  induction b using (measure A.len).wf.induction with
  | h b ih =>
    by_cases h : b = 1
    · simp [h,A.zero]
    obtain ⟨i,l⟩ := A.rightDesc h
    have h₁ := ih (b*A.s i) l
    have h₂ := A.rightStep (a*(b*A.s i)) i
    rw [mul_assoc, A.cancel'] at h₂
    omega

lemma invert_match (j i : S) (x : W) :
    A.s i*x⁻¹ = x⁻¹*A.s j ↔ A.s j*x = x*A.s i := by
  rw [← inv_inj, mul_inv_rev, mul_inv_rev, inv_inv, A.sinv, A.sinv, eq_comm]

/-- Matching of *all* simple reflections of two Levis. -/
def Sends (x : W) (I J : Finset S) : Prop :=
  (∀ i ∈ I, ∃ j ∈ J, A.s j*x = x*A.s i) ∧ (∀ j ∈ J, ∃ i ∈ I, A.s j*x = x*A.s i)

lemma sends_cut (x : W) (I J : Finset S) :
    A.Sends x (A.cut x⁻¹ I J) (A.cut x J I) := by
  constructor
  · intro i hi
    obtain ⟨h,j,hj,e⟩ := A.mem_cut.mp hi
    rw [A.invert_match] at e
    exact ⟨j,A.mem_cut.mpr ⟨hj,i,h,e⟩,e⟩
  intro j hj
  obtain ⟨h,i,hi,e⟩ := A.mem_cut.mp hj
  exact ⟨i,A.mem_cut.mpr ⟨hi,j,h,(A.invert_match _ _ _).mpr e⟩,e⟩

lemma sends_symm (h : A.Sends x I J) : A.Sends x⁻¹ J I := by
  simpa only [Sends, A.invert_match, and_comm] using h

lemma sends_card (h : A.Sends x I J) : I.card = J.card := by
  classical
  choose f hf ef using h.1
  refine Finset.card_bij f hf ?_ ?_
  · intro i hi k hk e
    apply A.inj
    apply mul_left_cancel (a := x)
    rw [← ef i hi, ← ef k hk, e]
  intro j hj
  obtain ⟨i,hi,e⟩ := h.2 j hj
  exact ⟨i,hi,A.inj _ _ (mul_right_cancel ((ef i hi).trans e.symm))⟩

lemma sends_par (h : A.Sends x I J) {a : W} (ha : a ∈ A.par I) :
    x*a*x⁻¹ ∈ A.par J := by
  refine A.walk (P := fun a => x*a*x⁻¹ ∈ A.par J) ?_ ?_ ha
  · simp
  intro i hi b _ hb
  obtain ⟨j,hj,e⟩ := h.1 i hi
  rw [← mul_assoc, ← e, mul_assoc, mul_assoc (A.s j)]
  rw [← mul_assoc x]
  exact (A.par J).mul_mem (A.gen hj) hb

lemma cut_eq (h : A.Sends x I J) : A.cut x J I = J :=
  Subset.antisymm (A.cut_sub _ _ _) (fun j hj => A.mem_cut.mpr ⟨hj,h.2 j hj⟩)

lemma sends_sub (h : A.Sends x I J) {H : Finset S} (sub : H ⊆ I) :
    A.Sends x H (A.cut x J H) := by
  refine ⟨fun i hi => ?_,fun _ hj => (A.mem_cut.mp hj).2⟩
  obtain ⟨j,hj,e⟩ := h.1 i (sub hi)
  exact ⟨j,A.mem_cut.mpr ⟨hj,i,hi,e⟩,e⟩

lemma cut_back (h : A.Sends x I J) {H : Finset S} (sub : H ⊆ I) :
    A.cut x⁻¹ I (A.cut x J H) = H := by
  ext i
  constructor
  · intro hi
    obtain ⟨_,j,hj,e⟩ := A.mem_cut.mp hi
    obtain ⟨_,k,hk,g⟩ := A.mem_cut.mp hj
    rw [A.invert_match,g] at e
    rwa [← A.inj k i (mul_left_cancel e)]
  intro hi
  obtain ⟨j,hj,e⟩ := (A.sends_sub h sub).1 i hi
  exact A.mem_cut.mpr ⟨sub hi,j,hj,(A.invert_match _ _ _).mpr e⟩

lemma longest_sq : A.longest * A.longest = 1 :=
  A.eq_one (by have := A.reverseLen A.longest; omega)

lemma longest_inv : A.longest⁻¹ = A.longest := inv_eq_of_mul_eq_one_right A.longest_sq

lemma reverseLeft (x : W) : A.len (A.longest * x) + A.len x = A.len A.longest := by
  rw [← A.inv (_ * _), mul_inv_rev, A.longest_inv, ← A.inv x]
  exact A.reverseLen _

lemma all_down (h : ∀ j, A.len (A.s j*x) < A.len x) : x = A.longest := by
  suffices x*A.longest = 1 from mul_right_cancel (this.trans A.longest_sq.symm)
  by_contra he
  obtain ⟨j,hj⟩ := A.desc _ he
  rw [← mul_assoc] at hj
  have := A.reverseLen (A.s j*x)
  have := A.reverseLen x
  have := h j
  omega

def twist (I : Finset S) : W := (A.factor I A.longest).choose
def longestIn (I : Finset S) : W := (A.factor I A.longest).choose_spec.choose

lemma split (I : Finset S) : A.Min I (A.twist I)⁻¹ ∧ A.longestIn I ∈ A.par I ∧
    A.longest = A.twist I * A.longestIn I := (A.factor I A.longest).choose_spec.choose_spec

lemma reverseIn (ha : x ∈ A.par I) : A.len (A.longestIn I*x) + A.len x = A.len (A.longestIn I) := by
  obtain ⟨m,hv,e⟩ := A.split I
  have l := A.reverseLeft x
  rw [e, mul_assoc, A.add_right m ((A.par I).mul_mem hv ha), A.add_right m hv] at l
  omega

lemma levi_sq (I : Finset S) : A.longestIn I * A.longestIn I = 1 :=
  A.eq_one (by have := A.reverseIn (A.split I).2.1; omega)

lemma twist_eq (I : Finset S) : A.twist I = A.longest * A.longestIn I := by
  rw [(A.split I).2.2, mul_assoc, A.levi_sq, mul_one]

lemma levi_sends (I : Finset S) : A.Sends (A.longestIn I) I I := by
  let v := A.longestIn I
  have hv : v ∈ A.par I := (A.split I).2.1
  have sq : v*v = 1 := A.levi_sq _
  have aux : ∀ i ∈ I, ∃ j ∈ I, A.s j*v = v*A.s i := by
    intro i hi
    have h := (A.par I).mul_mem (A.gen hi) hv
    have l := A.reverseIn h
    have l' := A.reverseIn (A.gen hi)
    rw [A.simpleLen] at l'
    have l'' : A.len (A.s i*v) = A.len (v*A.s i) := by
      rw [← A.inv (_*_), mul_inv_rev, inv_eq_of_mul_eq_one_right sq, A.sinv]
    change A.len (v * _) + _ = A.len v at l
    change A.len (v * _) + _ = A.len v at l'
    obtain ⟨j,hj,e⟩ := A.length_one ((A.par I).mul_mem hv h) (by omega)
    exact ⟨j,hj,by rw [e,mul_assoc,mul_assoc,sq,mul_one]⟩
  refine ⟨aux,fun j hj => ?_⟩
  obtain ⟨i,hi,e⟩ := aux j hj
  refine ⟨i,hi,(A.invert_match _ _ _).mp ?_⟩
  rwa [inv_eq_of_mul_eq_one_right (A.levi_sq I)]

variable [Fintype S]

lemma all_mem (x : W) : x ∈ A.par univ := by
  induction x using (measure A.len).wf.induction with
  | h x ih =>
    by_cases e : x = 1
    · simp [e]
    obtain ⟨j,hj⟩ := A.desc _ e
    simpa using (A.par univ).mul_mem (A.gen (mem_univ j)) (ih _ hj)

lemma opposition (I : Finset S) : A.Sends A.longest I (A.cut A.longest univ I) := by
  refine ⟨fun i hi => ?_, fun _ hj => (A.mem_cut.mp hj).2⟩
  have l := A.reverseLeft (A.s i)
  have r := A.reverseLen (A.longest * A.s i)
  rw [A.simpleLen] at l
  obtain ⟨j,hj,e⟩ := A.length_one (A.all_mem (A.longest * A.s i * A.longest)) (by omega)
  have he : A.s j * A.longest = A.longest * A.s i := by
    rw [e, mul_assoc, A.longest_sq, mul_one]
  exact ⟨j,A.mem_cut.mpr ⟨hj,i,hi,he⟩,he⟩

lemma twist_sends (I : Finset S) : A.Sends (A.twist I) I (A.cut A.longest univ I) := by
  rw [A.twist_eq]
  constructor
  · intro i hi
    obtain ⟨k,hk,e⟩ := (A.levi_sends I).1 i hi
    obtain ⟨j,hj,g⟩ := (A.opposition I).1 k hk
    exact ⟨j,hj,by rw [← mul_assoc,g,mul_assoc,e,mul_assoc]⟩
  intro j hj
  obtain ⟨k,hk,e⟩ := (A.opposition I).2 j hj
  obtain ⟨i,hi,g⟩ := (A.levi_sends I).2 k hk
  exact ⟨i,hi,by rw [← mul_assoc,e,mul_assoc,g,mul_assoc]⟩

def asc (x : W) : Finset S := univ.filter fun j => A.len x < A.len (A.s j*x)

@[simp] lemma mem_asc {j : S} : j ∈ A.asc x ↔ A.len x < A.len (A.s j*x) := by
  simp [asc]

lemma extreme (I : Finset S) : A.asc (A.twist I) = A.cut A.longest univ I := by
  obtain ⟨hm,hv,e⟩ := A.split I
  ext j
  constructor
  · intro hj
    have h := A.mem_asc.mp hj
    by_contra hn
    have h' : A.Min I (A.s j * A.twist I)⁻¹ := by
      rw [A.right_iff]
      intro i hi
      have ne : A.s j * A.twist I ≠ A.twist I * A.s i := by
        intro g
        obtain ⟨k,hk,he⟩ := (A.twist_sends I).1 i hi
        exact hn (by rwa [A.inj j k (mul_right_cancel (g.trans he.symm))])
      have := A.rightExchange j i _ ne
      have := A.rightStep (A.s j * A.twist I) i
      have := A.right_iff.mp hm i hi
      omega
    have l := A.reverseLen (A.s j)
    rw [A.simpleLen, e, ← mul_assoc, A.add_right h' hv, A.add_right hm hv] at l
    omega
  intro hj
  obtain ⟨i,hi,he⟩ := (A.twist_sends I).2 j hj
  rw [A.mem_asc, he]
  exact A.right_iff.mp hm i hi

/-- A free Boolean coordinate for every non-extremal right representative. -/
theorem free_coordinate (hm : A.Min I x⁻¹) (ne : x ≠ A.twist I) :
    ∃ j ∈ A.asc x, ¬ ∃ i ∈ I, A.s j*x = x*A.s i := by
  by_contra! h
  obtain ⟨_,hv,e⟩ := A.split I
  apply ne
  refine mul_right_cancel (show x * A.longestIn I = A.twist I * A.longestIn I from ?_)
  rw [← e]
  apply A.all_down
  intro j
  rw [A.add_right hm hv]
  by_cases hj : j ∈ A.asc x
  · obtain ⟨i,hi,g⟩ := h j hj
    rw [← mul_assoc,g,mul_assoc,A.add_right hm ((A.par I).mul_mem (A.gen hi) hv)]
    have l := A.reverseIn (A.gen hi)
    rw [A.simpleLen] at l
    rw [← A.inv (A.s i * _), mul_inv_rev, inv_eq_of_mul_eq_one_right (A.levi_sq I), A.sinv]
    omega
  rw [A.mem_asc] at hj
  rw [← mul_assoc]
  have := A.step j x
  have := A.triangle (A.s j*x) (A.longestIn I)
  omega

end Weyl
end LFInfra.AubertZelevinsky
