import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Averages
import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Relax

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Target.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- SPDX-License-Identifier: Apache-2.0
-- Finite-dimensional sign calculation, using the exact sequences of the
-- Goldbach-Proofs contributors, RedTeamAHeckeProgressionMoments.B02 and B03.

noncomputable section
namespace OGP.Dw
open R44 R40.PAdic R51 Module Finset
open R45 hiding Axis Seed home
open R47 (raised set_self set_else diff_swap diff_link)
open R49 (diff_witness)

variable {Ω : Spec} {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : Room Ω p)
variable {z : ℂ_[p]} {S : Set Ω.Axis} {i : Ω.Axis}

def Cleared (S : Set Ω.Axis) : Prop :=
  ∀ z : ℂ_[p], z ≠ 0 → eChar (curveChart h.fine) D z ∅ = eChar (curveChart h.fine) D z S

theorem cleared_empty : Cleared D h ∅ := fun _ _ => rfl

theorem Cleared.more (a : Cleared D h S) (e : i ∉ S) (u : Pre D h S i) :
    Cleared D h (insert i S) := fun z hz =>
  (a z hz).trans (eChar_step _ _ _ _ _ hz core_ready e (u.onto _ _ hz))

abbrev held (z : ℂ_[p]) (S : Set Ω.Axis) (F : Faces Ω.Axis) :=
  carrier (curveChart h.fine) D z S F

theorem last_maps (e : i ∉ S) (z : ℂ_[p]) (x : Board Ω p)
    (a : x ∈ held D h z S (highOn S i)) :
    R47.diff (curveChart h.fine) D i x ∈ held D h z S (lowOn S i) := by
  rw [held, carried] at a ⊢
  refine ⟨carried_by _ _ _ (curve_link h.fine D i) a.1,?_,?_⟩
  · intro v t
    obtain ⟨r,w,l,k,_⟩ := diff_witness _ _ _ _ _ t
    have g := a.2.1 w l
    rw [k] at g
    exact (low_add _ _ e _).mpr ⟨r,g⟩
  intro j t
  rw [← mul_apply_eq_comp,(diff_swap _ _ _ core_ready i).eq,mul_apply_eq_comp,a.2.2 j t,map_zero]

theorem last_kernel (e : insert i S = Set.univ) {x : Board Ω p}
    (m : x ∈ held D h z S (highOn S i)) (g : x ≠ 0)
    (r : R47.diff (curveChart h.fine) D i x = 0) : HasRoot D h.fine z := by
  have t := (higher_iff (curveChart h.fine) D i z S).mpr ⟨m,r⟩
  rw [e] at t
  have a := fixed_stable D (curveChart h.fine) Set.univ (allOn Set.univ)
  obtain ⟨y,k,u,l⟩ := R54.extract (z:=z) a t.2 g t.1
  have r : y ∈ R50.Root ((curveChart h.fine).frob D) z := by
    rw [R50.Root,Module.End.mem_maxGenEigenspace]
    refine ⟨1,?_⟩
    rw [pow_one]
    exact sub_eq_zero.mpr l
  exact ⟨y,u,((carrier_end _ _ _).mp ⟨r,k⟩).2,l⟩

theorem low_scalar (e : insert i S = Set.univ) (x : Board Ω p)
    (m : x ∈ held D h z S (lowOn S i)) :
    parity p (core Ω) x = (-((-1:ℂ_[p])^dim Ω)) • x := by
  apply box_ext
  intro v
  rw [signed,Equiv.refl_apply]
  change _ = -((-1:ℂ_[p])^dim Ω) * x v
  by_cases t : x v = 0
  · rw [t,mul_zero,mul_zero]
  have g := m.2.1 v t
  have j (a) : raised i v a = true := by
    have q : a ∈ insert i S := e.symm ▸ Set.mem_univ _
    rw [raised]
    by_cases b : a=i
    · subst a
      exact set_self _ _ _
    rw [set_else b _ _]
    exact g.1 _ ((Set.mem_insert_iff.mp q).resolve_left b)
  have w := flip_sign (p:=p) i v g.2
  have l : sign ℂ_[p] (raised i v) = (-1:ℂ_[p])^dim Ω := by
    simp only [sign,j,ite_true,prod_const,card_univ,dim]
  rw [← l, w,neg_neg]

theorem high_scalar (e : insert i S = Set.univ) (x : Board Ω p)
    (m : x ∈ held D h z S (highOn S i)) :
    parity p (core Ω) x = ((-1:ℂ_[p])^dim Ω) • x := by
  apply end_sign
  intro v j b
  by_contra t
  have m' := (high_insert i S v.face).mp (m.2.1 v t)
  rw [e] at m'
  exact Bool.false_ne_true (b.symm.trans (m' j (Set.mem_univ _)))

theorem sign_formula (hz : z ≠ 0) (a : Cleared D h S) (e : insert i S = Set.univ) :
    ((-1:ℤ)^dim Ω) * (curveChart h.fine).euler D z =
      (finrank ℂ_[p] (held D h z S (highOn S i)) : ℤ) -
      (finrank ℂ_[p] (held D h z S (lowOn S i)) : ℤ) := by
  have := finite_carrier (curveChart h.fine) D z S hz (allOn S)
  have := finite_carrier (curveChart h.fine) D z S hz (lowOn S i)
  have := finite_carrier (curveChart h.fine) D z S hz (highOn S i)
  have b := (p_short (curveChart h.fine) D i z S).trace
    (parity_stable _ _ _ _ _) (B:=(parity p (core Ω)).toLinearMap)
      (fun w _ => cut_parity i w)
  have l := a z hz
  rw [char_start _ _ _ hz,eChar,b,tr_scalar _ _ _ (low_scalar D h e),
    tr_scalar _ _ _ (high_scalar D h e)] at l
  apply Int.cast_injective (α:=ℂ_[p])
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sub,
    Int.cast_natCast,held]
  rw [l,mul_add,neg_mul,mul_neg,← mul_assoc,← mul_assoc,← mul_pow,neg_mul_neg,
    one_mul,one_pow,one_mul,add_comm,sub_eq_add_neg]
  simp only [one_mul,held]

theorem gain_root (hz : z ≠ 0) (a : Cleared D h S) (e : insert i S = Set.univ)
    (g : i ∉ S) (b : 0 < ((-1:ℤ)^dim Ω) * (curveChart h.fine).euler D z) :
    HasRoot D h.fine z := by
  rw [sign_formula D h hz a e,sub_pos] at b
  have t : finrank ℂ_[p] (held D h z S (lowOn S i)) <
      finrank ℂ_[p] (held D h z S (highOn S i)) := by exact_mod_cast b
  have := finite_carrier (curveChart h.fine) D z S hz (lowOn S i)
  obtain ⟨x,m,u,r⟩ := R64.large_kernel (R47.diff (curveChart h.fine) D i).toLinearMap
    (last_maps D h g z) t
  exact last_kernel D h e m u r
end OGP.Dw
