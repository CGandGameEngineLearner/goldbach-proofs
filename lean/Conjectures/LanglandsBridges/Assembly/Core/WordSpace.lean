import Conjectures.LanglandsBridges.Assembly.Core.ExcursionLabel

noncomputable section
namespace ExcLabel
open Module
variable {k Γ J : Type} [Field k] [Group J]
  {n : ℕ} (r : J →* Matrix (Fin n) (Fin n) k)

def Words (S : Finset Γ) := {l : List Γ | ∀ g ∈ l, g ∈ S}
def wordEval (x : Γ → J) (l : List Γ) := (l.map x).prod
def wordSpace (S : Finset Γ) (x : Γ → J) :=
  alg J n r (wordEval x '' Words S)

theorem wordSpan (S : Finset Γ) (x : Γ → J) :
    ∃ T : Finset (List Γ), (T : Set (List Γ)) ⊆ Words S ∧
      wordSpace r S x = alg J n r (wordEval x '' (T : Set (List Γ))) := by
  classical
  let V := r '' (wordEval x '' Words S)
  obtain ⟨B,hB,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := k) V).mp
    (IsNoetherian.noetherian _)
  have pre (a : B) : ∃ l ∈ Words S, r (wordEval x l) = a.val := by
    obtain ⟨_,⟨l,hl,rfl⟩,he⟩ := hB a.property
    exact ⟨l,hl,he⟩
  choose w hw eq using pre
  refine ⟨Finset.univ.image w,?_,?_⟩
  · intro l hl
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
    exact hw a
  · change Submodule.span k V = Submodule.span k _
    rw [hspan]
    congr 1
    ext a
    constructor
    · intro ha
      exact ⟨_,⟨w ⟨a,ha⟩,Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩,rfl⟩,eq ⟨a,ha⟩⟩
    · rintro ⟨_,⟨l,hl,rfl⟩,rfl⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hl
      rw [eq]
      exact b.property

theorem wordMember {S : Finset Γ} (x : Γ → J) {l : List Γ} (hl : l ∈ Words S) :
    r (wordEval x l) ∈ wordSpace r S x :=
  Submodule.subset_span ⟨_,⟨l,hl,rfl⟩,rfl⟩

theorem wordClosed (S : Finset Γ) (x : Γ → J) :
    1 ∈ wordSpace r S x ∧ ∀ a ∈ wordSpace r S x, ∀ b ∈ wordSpace r S x, a*b ∈ wordSpace r S x := by
  constructor
  · simpa [wordEval] using wordMember r x (S := S) (l := []) (by simp [Words])
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy
  | mem y hy =>
    obtain ⟨_,⟨l,hl,rfl⟩,rfl⟩ := hy
    induction hb using Submodule.span_induction with
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
    | mem y hy =>
      obtain ⟨_,⟨m,hm,rfl⟩,rfl⟩ := hy
      have he : l ++ m ∈ Words S := fun g hg => (List.mem_append.mp hg).elim (hl g) (hm g)
      simpa [wordEval] using wordMember r x he

theorem letters_le (S : Finset Γ) (x : Γ → J) :
    alg J n r (x '' (S : Set Γ)) ≤ wordSpace r S x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  simpa [wordEval] using wordMember r x (S := S) (l := [g]) (by simpa [Words] using hg)
end ExcLabel
#print axioms ExcLabel.wordSpan
#print axioms ExcLabel.wordClosed
#print axioms ExcLabel.letters_le
