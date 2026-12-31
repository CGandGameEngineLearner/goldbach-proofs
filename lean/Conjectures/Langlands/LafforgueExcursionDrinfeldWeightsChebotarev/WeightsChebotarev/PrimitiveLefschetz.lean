
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.MonodromyFiltration
import Mathlib.Algebra.DirectSum.Module


/-! The j-th summand is detected by a power killing all earlier summands.
This proves internal directness even for unbounded index sets. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev
open Module LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {N : Module.End K V} {m : ℕ}

abbrev Grade (N : Module.End K V) := Gr (M N)

def descend (N : Module.End K V) {k l : ℤ} (a : ℕ) (e : k - 2*a = l) :
    Grade N k →ₗ[K] Grade N l :=
  graded (N ^ a) (fun _ hx => lower e hx) (fun _ hx => lower (by omega) hx)

theorem descend_cls {k l : ℤ} {a : ℕ} {x : V} (e : k - 2*a = l) (hx : x ∈ M N k) :
    descend N a e (cls x hx) = cls ((N ^ a) x) (lower e hx) := rfl

theorem descend_zero {k l : ℤ} {a : ℕ} {x : V} (e : k - 2*a = l) (hx : x ∈ M N k) :
    descend N a e (cls x hx) = 0 ↔ (N ^ a) x ∈ M N (l-1) := cls_zero

theorem descend_injective {r j : ℕ} {k : ℤ} (e : (r : ℤ)-2*j = k) (hj : j ≤ r) :
    Function.Injective (descend N j e) := by
  apply LinearMap.ker_eq_bot.mp
  refine bot_unique fun z hz => ?_
  obtain ⟨x,hx,rfl⟩ := represent z
  have h := (descend_zero e hx).mp hz
  have hh := lower (a := r-j) (l := -(r : ℤ)-1) (by omega) h
  rw [← iter, Nat.sub_add_cancel hj] at hh
  exact cls_zero.mpr (cancel hh)

def primitive (N : Module.End K V) (r : ℕ) : Submodule K (Grade N r) :=
  ker (descend N (k := r) (l := -(r : ℤ)-2) (r+1) (by omega))

theorem prim_iff {r : ℕ} {x : V} {hx : x ∈ M N r} :
    cls x hx ∈ primitive N r ↔ (N ^ (r+1)) x ∈ M N (-(r : ℤ)-2-1) :=
  cls_zero (h := lower (a := r+1) (l := -(r : ℤ)-2) (by omega) hx)

/-- Invalid starting grades contribute the zero summand. -/
def summand (N : Module.End K V) (k : ℤ) (j : ℕ) : Submodule K (Grade N k) :=
  if h : 0 ≤ k + 2*j then
    (primitive N (k + 2*j).toNat).map (descend N j (by omega))
  else ⊥

theorem summand_eq {r j : ℕ} {k : ℤ} (e : (r : ℤ)-2*j = k) :
    summand N k j = (primitive N r).map (descend N j e) := by
  unfold summand
  rw [dite_eq_left (by omega)]
  have eq : (k + 2*j).toNat = r := by omega
  subst r
  rfl

theorem in_summand {k : ℤ} {j : ℕ} {z : Grade N k} (hz : z ∈ summand N k j)
    (hne : z ≠ 0) :
    ∃ (r : ℕ) (e : (r : ℤ)-2*j = k) (x : V) (hx : x ∈ M N r),
      (N ^ (r+1)) x ∈ M N (-(r : ℤ)-2-1) ∧ descend N j e (cls x hx) = z := by
  by_cases h : 0 ≤ k + 2*j
  · let r := (k + 2*j).toNat
    have e : (r : ℤ)-2*j = k := by omega
    rw [summand_eq e] at hz
    obtain ⟨y,hy,he⟩ := hz
    obtain ⟨x,hx,rfl⟩ := represent y
    exact ⟨r,e,x,hx,prim_iff.mp hy,he⟩
  simp [summand, h, hne] at hz

theorem annihilate {k l : ℤ} {a j : ℕ} (e : k-2*a = l) (hj : k+j < a) :
    summand N k j ≤ ker (descend N a e) := by
  intro z hz
  by_cases h : z = 0
  · rw [h]; exact Submodule.zero_mem _
  obtain ⟨r,er,x,hx,hp,rfl⟩ := in_summand hz h
  rw [mem_ker, descend_cls, descend_zero, ← iter]
  have ht := lower (a := a+j-(r+1)) (l := l-1) (by omega) hp
  rw [← iter, Nat.sub_add_cancel (by omega)] at ht
  exact ht

theorem separation {k : ℤ} {s : Finset ℕ} {j : ℕ} (hs : ∀ i ∈ s, i < j) :
    Disjoint (summand N k j) (s.sup (summand N k)) := by
  refine Submodule.disjoint_def.mpr fun z hz hz' => ?_
  by_contra h
  obtain ⟨r,er,x,hx,hp,rfl⟩ := in_summand hz h
  by_cases hj : j ≤ r
  · have e : k - 2*(↑(r-j : ℕ)) = -(r : ℤ) := by omega
    have hb : s.sup (summand N k) ≤ ker (descend N (r-j) e) :=
      Finset.sup_le fun i hi => annihilate e (by have := hs i hi; omega)
    have hh := hb hz'
    rw [mem_ker, descend_cls, descend_zero, ← iter, Nat.sub_add_cancel hj] at hh
    exact h (by rw [cls_zero.mpr (cancel hh), map_zero])
  exact h (annihilate (N := N) er (j := 0) (by omega)
    (by rw [summand_eq (r := r) (j := 0) (k := r) (by omega)]
        exact ⟨cls x hx, prim_iff.mpr hp, by rw [descend_cls]; simp⟩))

theorem independent (N : Module.End K V) (k : ℤ) : iSupIndep (summand N k) := by
  apply iSupIndep_iff_supIndep.mpr
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact Finset.supIndep_empty _
  | insert j s hs ih => exact ih.insert (separation hs)

theorem spanning (hn : N ^ (m+1) = 0) (k : ℤ) : iSup (summand N k) = ⊤ := by
  let S := iSup (summand N k)
  let Q := ((M N (k-1)).submoduleOf (M N k)).mkQ
  have gen : M N k ≤ (S.comap Q).map (M N k).subtype := by
    apply generate hn
    intro j r x hr hx
    have hm := kernel hx
    have hy : (N ^ j) x ∈ M N k := increasing N hr (lower rfl hm)
    refine ⟨⟨_,hy⟩, ?_, rfl⟩
    change cls _ hy ∈ S
    by_cases e : (r : ℤ)-2*j = k
    · apply Submodule.mem_iSup_of_mem j
      rw [summand_eq e]
      exact ⟨cls x hm, prim_iff.mpr (by rw [hx]; exact Submodule.zero_mem _), rfl⟩
    rw [cls_zero.mpr (increasing N (show (r : ℤ)-2*j ≤ k-1 by omega) (lower rfl hm))]
    exact S.zero_mem
  refine top_unique fun z _ => ?_
  obtain ⟨x,hx,rfl⟩ := represent z
  obtain ⟨⟨y,hy⟩,hs,he⟩ := gen hx
  change y = x at he
  subst y
  exact hs

theorem primitiveDecomposition (hn : N ^ (m+1) = 0) (k : ℤ) :
    DirectSum.IsInternal (summand N k) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (independent N k) (spanning hn k)

end LanglandsGaloisGeo.WeightsChebotarev
