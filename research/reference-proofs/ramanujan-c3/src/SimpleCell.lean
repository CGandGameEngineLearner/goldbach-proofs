import CorootExistence
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

open MvPolynomial

theorem open_generates (hir : ZIrreducible J) (M : Subgroup (GLPoints n K)) (q : Reg n K)
    (hn : ∃ x ∈ J, eval (entriesInv x) q ≠ 0)
    (ho : ∀ x ∈ J, eval (entriesInv x) q ≠ 0 → x ∈ M) : J ≤ M := by
  intro g hg
  have ht : ∃ x ∈ J, eval (entriesInv x) (bind₁ (GRHull.leftSlots g) q) ≠ 0 := by
    obtain ⟨x,hx,e⟩ := hn
    exact ⟨g⁻¹*x,J.mul_mem (J.inv_mem hg) hx,by rwa [GRHull.eval_leftShift,mul_inv_cancel_left]⟩
  obtain ⟨x,hx,h₁,h₂⟩ := hir _ _ hn ht
  rw [GRHull.eval_leftShift] at h₂
  simpa using M.mul_mem (ho _ (J.mul_mem hg hx) h₂) (M.inv_mem (ho x hx h₁))

def SimpleCell : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (m d : ℕ)
    (A B : Subgroup (GLPoints m k)), GeomReductive A → IsBorelOf B A →
    ∀ S : TorusChart d A, S.t.range ≤ B →
    ∀ u : Weight d → k → GLPoints m k,
    (∀ b, SimpleWeight S B b → RootMap S A (-b) (u b)) →
    ∃ q : Reg m k, (∃ x ∈ A, eval (entriesInv x) q ≠ 0) ∧
      ∀ x ∈ A, eval (entriesInv x) q ≠ 0 →
        ∃ l : List (GLPoints m k), l.prod = x ∧
          ∀ y ∈ l, y ∈ B ∨ ∃ b z, SimpleWeight S B b ∧ y = u b z

theorem simple_generates [IsAlgClosed K] (cell : SimpleCell) (red : GeomReductive J)
    (B M : Subgroup (GLPoints n K)) (hb : IsBorelOf B J) (ht : T.t.range ≤ B) (h : B ≤ M)
    (hs : ∀ b, SimpleWeight T B b → Positive T M (-b)) (hm : M ≤ J) : J ≤ M := by
  classical
  choose! u hu using hs
  have hr (b) (h' : SimpleWeight T B b) : RootMap T J (-b) (u b) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu b h'
    exact ⟨h₁,h₂,h₃,fun z => hm (h₄ z),h₅⟩
  obtain ⟨q,hq,he⟩ := cell K n r J B red hb T ht u hr
  apply open_generates red.2.1 M q hq
  intro x hx e
  obtain ⟨l,rfl,hl⟩ := he x hx e
  apply M.list_prod_mem
  intro y hy
  rcases hl y hy with h₁|⟨b,z,hb',rfl⟩
  · exact h h₁
  · exact (hu b hb').2.2.2.1 z
