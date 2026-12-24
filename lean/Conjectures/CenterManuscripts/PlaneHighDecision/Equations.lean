import Conjectures.CenterManuscripts.PlaneHighDecision.Probe

namespace Conjectures.CenterManuscripts.PlaneHighAux.Code

open Primrec
open SystemOps (L P)

def systemFor (x y : T) (l : Input) : List L :=
  condition x y :: zeros (total x y l)

def system (l : Input) : List L :=
  systemFor (block (bound l) 1) (block (bound l) 4) l

theorem systemP : Primrec system := by
  have x := blockP.comp boundP (const 1)
  have y := blockP.comp boundP (const 4)
  exact list_cons.comp (conditionP.comp x y) (zerosP.comp (totalP x y Primrec.id))

theorem sound (ρ : Env) (l : Input) (x y : T)
    (hx : small (bound l) (decode ρ x)) (hy : small (bound l) (decode ρ y))
    (h : ∀ c ∈ systemFor x y l, val ρ c = 0) : bounded Ground l := by
  rw [systemFor, List.forall_mem_cons, condition_ok] at h
  have hr := (test_iff (param ρ 0) (param ρ 1) (decode ρ x) (decode ρ y)).mpr
    ⟨_, _, _, _, _, left_ne_zero_of_mul_eq_one h.1⟩
  obtain ⟨he, hr, hs, hv⟩ := hr
  exact ⟨_, _, _, _, hx, hy, he, hr, hs, hv,
    (zeros_ok (total_ok (start ρ x hr) (start ρ y hs) l)).mp h.2⟩

theorem complete (l : Input) (hl : bounded Ground l) :
    ∃ ρ : Env, ∀ c ∈ system l, val ρ c = 0 := by
  obtain ⟨a, b, r, s, hr, hs, he, hrd, hsd, hv, hz⟩ := hl
  obtain ⟨u, v, w, t, z, ht⟩ := (test_iff a b r s).mp ⟨he, hrd, hsd, hv⟩
  let f : ℕ → Ground
    | 0 => a
    | 1 => b
    | 2 => u
    | 3 => v
    | 4 => w
    | 5 => t
    | 6 => z
    | _ => (testVal r s a b u v w t z)⁻¹
  obtain ⟨ρ, hf, hr', hs'⟩ := assign _ _ _ hr hs f
  refine ⟨ρ, ?_⟩
  rw [system, systemFor, List.forall_mem_cons, condition_ok]
  constructor
  · rw [hr', hs', hf]
    exact mul_inv_cancel₀ ht
  · have h₁ := start ρ (block (bound l) 1) (by rw [hr']; exact hrd)
    have h₂ := start ρ (block (bound l) 4) (by rw [hs']; exact hsd)
    apply (zeros_ok (total_ok h₁ h₂ l)).mpr
    rw [hr', hs']
    unfold model
    rw [hf]
    exact hz

theorem solution (l : Input) :
    (∃ ρ : Env, ∀ c ∈ system l, MvPolynomial.aeval ρ (P c) = 0) ↔ bounded Ground l := by
  constructor
  · rintro ⟨ρ, h⟩
    exact sound ρ l _ _ (block_small ρ _ 1) (block_small ρ _ 4) h
  · exact complete l

theorem decision :
    ∃ f : Input → Bool, Computable f ∧ ∀ l, (f l = true ↔ bounded Ground l) := by
  obtain ⟨f, hf, h⟩ := Conjectures.CenterManuscripts.SystemAlgebraicDecision
  exact ⟨fun l => f (system l), hf.comp systemP.to_comp,
    fun l => (h (system l)).trans (solution l)⟩

end Conjectures.CenterManuscripts.PlaneHighAux.Code
