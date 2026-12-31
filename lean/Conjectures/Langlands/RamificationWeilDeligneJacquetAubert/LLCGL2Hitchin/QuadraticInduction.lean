
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.WDModels
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.Index


/-! Index-two induction without selecting a type of quadratic extension.
Coordinates are evaluations at 1 and t of the function f(hg) = χ(h)f(g).
The determinant is the sign times χ applied to the two transfer factors. -/


noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

namespace Quadratic
open WD
variable {G K : Type*} [Group G] [Field K] {H : Subgroup G} {t : G}
  (d : H.index = 2) (ht : t ∉ H) (χ : H →* Kˣ)

include d ht in
lemma outside {g : G} (hg : g ∉ H) : g * t⁻¹ ∈ H := by
  rw [Subgroup.mul_mem_iff_of_index_two d, H.inv_mem_iff]
  exact iff_of_false hg ht

open scoped Classical in
def sectionAt (g : G) : (K × K) →ₗ[K] K :=
  if hg : g ∈ H then (χ ⟨g,hg⟩).val • LinearMap.fst K K K
  else (χ ⟨g*t⁻¹, outside d ht hg⟩).val • LinearMap.snd K K K

lemma inside_eval (v : K × K) {g : G} (hg : g ∈ H) :
    sectionAt d ht χ g v = (χ ⟨g,hg⟩).val * v.1 := by
  rw [sectionAt, dite_eq_left hg]
  rfl

lemma outside_eval (v : K × K) {g : G} (hg : g ∉ H) :
    sectionAt d ht χ g v = (χ ⟨g*t⁻¹, outside d ht hg⟩).val * v.2 := by
  rw [sectionAt, dite_eq_right hg]
  rfl

lemma covariant (v : K × K) {h : G} (hh : h ∈ H) (g : G) :
    sectionAt d ht χ (h*g) v = (χ ⟨h,hh⟩).val * sectionAt d ht χ g v := by
  by_cases hg : g ∈ H
  · rw [inside_eval d ht χ v (H.mul_mem hh hg), inside_eval d ht χ v hg,
      ← mul_assoc, ← Units.val_mul, ← map_mul]
    rfl
  · have hn : h*g ∉ H := fun he => hg ((Subgroup.mul_mem_iff_of_index_two d).mp he |>.mp hh)
    rw [outside_eval d ht χ v hn, outside_eval d ht χ v hg,
      ← mul_assoc, ← Units.val_mul, ← map_mul]
    congr 3
    exact Subtype.ext (mul_assoc _ _ _)

def act (g : G) : End K (K × K) :=
  (sectionAt d ht χ g).prod (sectionAt d ht χ (t*g))

lemma translate (v : K × K) (x g : G) :
    sectionAt d ht χ x (act d ht χ g v) = sectionAt d ht χ (x*g) v := by
  by_cases h : x ∈ H
  · rw [inside_eval d ht χ _ h, covariant d ht χ v h]
    rfl
  · rw [outside_eval d ht χ _ h]
    change _ * sectionAt d ht χ (t*g) v = _
    rw [← covariant d ht χ v (outside d ht h), mul_assoc, inv_mul_cancel_left]

def induced : Representation K G (K × K) where
  toFun := act d ht χ
  map_one' := by
    apply LinearMap.ext
    intro v
    change (sectionAt d ht χ 1 v, sectionAt d ht χ (t*1) v) = v
    rw [mul_one, inside_eval d ht χ v H.one_mem, outside_eval d ht χ v ht,
      show (⟨t*t⁻¹, outside d ht ht⟩ : H) = 1 from Subtype.ext (mul_inv_cancel _)]
    change ((χ 1).val * v.1, (χ 1).val * v.2) = v
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · exact (translate d ht χ v g h).symm
    · change sectionAt d ht χ (t*(g*h)) v = sectionAt d ht χ (t*g) (act d ht χ h v)
      rw [translate, mul_assoc]

def conjugate : H →* Kˣ where
  toFun h := χ ⟨t*h.val*t⁻¹, outside d ht (by
    rw [Subgroup.mul_mem_iff_of_index_two d]
    exact fun e => ht (e.mpr h.prop))⟩
  map_one' := by
    rw [show (⟨_,_⟩ : H) = 1 from Subtype.ext (by simp)]
    exact map_one χ
  map_mul' x y := by
    rw [← map_mul]
    apply congrArg χ
    apply Subtype.ext
    simp [mul_assoc]

lemma diagonal (h : H) (v : K × K) :
    induced d ht χ h.val v = ((χ h).val * v.1, (conjugate d ht χ h).val * v.2) := by
  have hn : t*h.val ∉ H := by
    rw [Subgroup.mul_mem_iff_of_index_two d]
    exact fun e => ht (e.mpr h.prop)
  change (sectionAt d ht χ h.val v, sectionAt d ht χ (t*h.val) v) = _
  rw [inside_eval d ht χ v h.prop, outside_eval d ht χ v hn]
  rfl

lemma exchange_t (v : K × K) :
    induced d ht χ t v = (v.2, (χ ⟨t*t, Subgroup.mul_self_mem_of_index_two d t⟩).val * v.1) := by
  change (sectionAt d ht χ t v, sectionAt d ht χ (t*t) v) = _
  rw [outside_eval d ht χ v ht, inside_eval d ht χ v (Subgroup.mul_self_mem_of_index_two d t),
    show (⟨t*t⁻¹, outside d ht ht⟩ : H) = 1 from Subtype.ext (mul_inv_cancel _)]
  simp

theorem det_inside (h : H) :
    LinearMap.det (induced d ht χ h.val) = (χ h * conjugate d ht χ h).val := by
  refine det_diagonal (A := induced d ht χ h.val) (a := (χ h).val)
    (b := (conjugate d ht χ h).val) standard_plane standard_independent ?_ ?_
  all_goals simp [diagonal]

theorem det_outside {g : G} (hg : g ∉ H) :
    LinearMap.det (induced d ht χ g) =
      -(χ ⟨g*g, Subgroup.mul_self_mem_of_index_two d g⟩).val := by
  let A := induced d ht χ g
  let v : K × K := (1,0)
  have h : t*g ∈ H := (Subgroup.mul_mem_iff_of_index_two d).mpr (iff_of_false ht hg)
  have eq : A v = (0, (χ ⟨t*g,h⟩).val) := by
    change (sectionAt d ht χ g v, sectionAt d ht χ (t*g) v) = _
    rw [outside_eval d ht χ _ hg, inside_eval d ht χ _ h]
    simp [v]
  have hi : LinearIndependent K ![v, A v] := by
    rw [eq]
    apply linearIndependent_fin2.mpr
    simp [v]
  refine det_exchange (A := A) (r := (χ ⟨g*g, Subgroup.mul_self_mem_of_index_two d g⟩).val)
    standard_plane hi ?_
  change induced d ht χ g (induced d ht χ g v) = _
  rw [← mul_apply_eq_comp, ← map_mul]
  have e := diagonal d ht χ ⟨g*g, Subgroup.mul_self_mem_of_index_two d g⟩ v
  refine e.trans ?_
  simp [v]

/-- Irreducibility tested on all invariant subspaces. -/
def Irred (ρ : Representation K G (K × K)) : Prop :=
  ∀ S : Submodule K (K × K), (∀ g : G, ∀ x ∈ S, ρ g x ∈ S) → S = ⊥ ∨ S = ⊤

lemma regular_irred (h : χ ≠ conjugate d ht χ) : Irred (induced d ht χ) := by
  obtain ⟨u,hu⟩ : ∃ u, (χ u).val ≠ (conjugate d ht χ u).val := by
    by_contra! e
    exact h (MonoidHom.ext fun i => Units.ext (e i))
  intro S hs
  by_contra! bad
  obtain ⟨v, hv, ne⟩ := S.ne_bot_iff.mp bad.1
  have ne' : (⟨v,hv⟩ : S) ≠ 0 := fun e => ne (congrArg Subtype.val e)
  have hd : finrank K S = 1 := by
    have lo : 0 < finrank K S := finrank_pos_iff_exists_ne_zero.mpr ⟨_, ne'⟩
    have hi := Submodule.finrank_lt bad.2
    rw [standard_plane] at hi
    omega
  have eig (g : G) : ∃ c : K, induced d ht χ g v = c • v := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd ne' ⟨_, hs g v hv⟩
    exact ⟨c, congrArg Subtype.val hc.symm⟩
  obtain ⟨a, ha⟩ := eig u.val
  obtain ⟨b, hb⟩ := eig t
  have eq := eigenline (A := induced d ht χ u.val) standard_plane standard_independent
    (a := (χ u).val) (b := (conjugate d ht χ u).val)
    (by simp [diagonal]) (by simp [diagonal]) hu ne ha
  rw [exchange_t] at hb
  rcases eq with ⟨_, c, hc⟩ | ⟨_, c, hc⟩
  · rw [← hc] at hb ne
    have hz : c = 0 := by simpa using congrArg Prod.snd hb
    exact ne (by rw [hz, zero_smul])
  · rw [← hc] at hb ne
    have hz : c = 0 := by simpa using congrArg Prod.fst hb
    exact ne (by rw [hz, zero_smul])

theorem irreducible_iff [IsAlgClosed K] :
    Irred (induced d ht χ) ↔ χ ≠ conjugate d ht χ := by
  refine ⟨fun irr e => ?_, regular_irred d ht χ⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    (χ ⟨t*t, Subgroup.mul_self_mem_of_index_two d t⟩).val (by decide : 0 < 2)
  let v : K × K := (1,c)
  have eigen (g : H) : induced d ht χ g.val v = (χ g).val • v := by
    rw [diagonal, ← e]
    rfl
  have ht' : induced d ht χ t v = c • v := by
    rw [exchange_t, ← hc]
    simp [v, sq]
  have all_eig (g : G) : ∃ a : K, induced d ht χ g v = a • v := by
    by_cases hg : g ∈ H
    · exact ⟨_, eigen ⟨g,hg⟩⟩
    · let x : H := ⟨g*t⁻¹, outside d ht hg⟩
      refine ⟨c * (χ x).val, ?_⟩
      calc
        _ = induced d ht χ (x.val*t) v := by simp [x]
        _ = _ := by rw [map_mul, mul_apply_eq_comp, ht', map_smul, eigen, smul_smul]
  let S := Submodule.span K {v}
  have hs : ∀ g, ∀ x ∈ S, induced d ht χ g x ∈ S := by
    intro g x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, hb⟩ := all_eig g
    rw [map_smul, hb]
    exact S.smul_mem _ (S.smul_mem _ (Submodule.mem_span_singleton_self v))
  have hd : finrank K S = 1 := finrank_span_singleton (by simp [v] : v ≠ 0)
  rcases irr S hs with he | he
  · rw [he, finrank_bot] at hd
    contradiction
  · rw [he, finrank_top, standard_plane] at hd
    contradiction

end Quadratic
end LanglandsGaloisGeo.LLCGL2Hitchin

