import Conjectures.LanglandsBridges.Assembly.Core.TorusArc
namespace LiuEisenstein
noncomputable section

variable {G : Type} [Group G] {Γ M Q : Subgroup G} {n : ℕ} {D : Chart n}

/-- Levi projection, one inducing function and the product of the
modulus half-character and the varying unramified twist. -/
structure LeviSection (D : Chart n) (Γ M Q : Subgroup G) where
  L : Type
  [grp : Group L]
  proj : Q →* L
  onto : Function.Surjective proj
  φ : L → ℂ
  ne : φ ≠ 0
  twist : D.Ω → L →* ℂˣ
  left : ∀ u : Q, u.val ∈ Γ → ∀ l, φ (proj u * l) = φ l
  right : ∀ u : Q, u.val ∈ M → ∀ l, φ (l * proj u) = φ l
  trivial_left : ∀ x (u : Q), u.val ∈ Γ → twist x (proj u) = 1
  trivial_right : ∀ x (u : Q), u.val ∈ M → twist x (proj u) = 1

namespace LeviSection

attribute [local instance] grp
variable (S : LeviSection D Γ M Q)

def value (x : D.Ω) (u : Q) : ℂ :=
  (S.twist x (S.proj u) : ℂ) * S.φ (S.proj u)

/-- Extend by zero outside Q M. The next lemma removes the chosen lift. -/
def induce (x : D.Ω) (g : G) : ℂ := by
  classical
  exact if h : ∃ q : Q, q.val⁻¹*g ∈ M then S.value x h.choose else 0

theorem formula (x : D.Ω) (q : Q) (m : G) (hm : m ∈ M) :
    S.induce x (q.val*m) = S.value x q := by
  classical
  have h : ∃ a : Q, a.val⁻¹*(q.val*m) ∈ M := ⟨q,by simpa using hm⟩
  unfold induce
  rw [dite_eq_left h]
  let b := q⁻¹ * h.choose
  have hb : b.val ∈ M := by
    have hv := M.mul_mem hm (M.inv_mem h.choose_spec)
    simpa [b,mul_assoc] using hv
  have he : S.value x (q*b) = S.value x q := by
    simp only [value,map_mul,S.trivial_right x _ hb,S.right b hb,mul_one]
  simpa [b] using he

theorem nonzero (x : D.Ω) : S.induce x ≠ 0 := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp S.ne
  obtain ⟨q,rfl⟩ := S.onto l
  intro he
  have hv : S.value x q = 0 := (S.formula x q 1 M.one_mem).symm.trans (congrFun he _)
  exact mul_ne_zero (Units.ne_zero _) (show S.φ (S.proj q) ≠ 0 from hl) hv

theorem invariant_right (x : D.Ω) (m : G) (hm : m ∈ M) (g : G) :
    S.induce x (g*m) = S.induce x g := by
  by_cases h : ∃ q : Q, q.val⁻¹*g ∈ M
  · obtain ⟨q,hq⟩ := h
    have e := (S.formula x q _ (M.mul_mem hq hm)).trans (S.formula x q _ hq).symm
    simpa only [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel,one_mul] using e
  have ht : ¬ ∃ q : Q, q.val⁻¹*(g*m) ∈ M := by
    rintro ⟨q,hq⟩
    exact h ⟨q,by simpa [← mul_assoc] using M.mul_mem hq (M.inv_mem hm)⟩
  simp only [induce,dite_eq_right ht,dite_eq_right h]

theorem invariant_left (x : D.Ω) (u : G) (hu : u ∈ Γ) (huQ : u ∈ Q) (g : G) :
    S.induce x (u*g) = S.induce x g := by
  let a : Q := ⟨u,huQ⟩
  by_cases h : ∃ q : Q, q.val⁻¹*g ∈ M
  · obtain ⟨q,hq⟩ := h
    have he : S.value x (a*q) = S.value x q := by
      simp only [value,map_mul,S.trivial_left x a hu,S.left a hu,one_mul]
    have e := (S.formula x (a*q) _ hq).trans (he.trans (S.formula x q _ hq).symm)
    simpa [a,mul_assoc] using e
  have ht : ¬ ∃ q : Q, q.val⁻¹*(u*g) ∈ M := by
    rintro ⟨q,hq⟩
    exact h ⟨a⁻¹*q,by simpa [a,mul_assoc] using hq⟩
  simp only [induce,dite_eq_right ht,dite_eq_right h]

end LeviSection
end
end LiuEisenstein
#print axioms LiuEisenstein.LeviSection.formula
#print axioms LiuEisenstein.LeviSection.nonzero
#print axioms LiuEisenstein.LeviSection.invariant_left
#print axioms LiuEisenstein.LeviSection.invariant_right
