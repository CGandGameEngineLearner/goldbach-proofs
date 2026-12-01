import CoarseAssembly
import VariableMinor
import ActiveSlabs
import SkipFirstEdge
open Real TernaryGoldbach GoldbachEnergy GoldbachBoxes
namespace GoldbachFinite

theorem ternary_past_first_table (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    (bg : BinaryGoldbachUpTo 593427240836)
    (r01 : slab01Numbers)
    (r02 : slab02Numbers)
    (r03 : slab03Numbers)
    (r04 : slab04Numbers)
    (r05 : slab05Numbers)
    (r06 : slab06Numbers)
    (r07 : slab07Numbers)
    (r08 : slab08Numbers)
    (r09 : slab09Numbers)
    (r10 : slab10Numbers)
    (r11 : slab11Numbers)
    (r12 : slab12Numbers)
    (r13 : slab13Numbers)
    (r14 : slab14Numbers)
    (r15 : slab15Numbers)
    (r16 : slab16Numbers)
    : Statement := by
  apply ternary_of_variable_minor rh grh (H:=22111400298009096324) (B:=593427240836)
    (by norm_num) (by norm_num) (by norm_num) (by decide) first_edge_window bg
  intro n _ hn hl
  have hN : 2*10^19 ≤ (n:ℝ) := by exact_mod_cast (show 2*10^19 ≤ n by omega)
  have fromEdge : (356341/8000:ℝ) < Real.log n :=
    first_edge_lt_log.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  apply Coarse.bounded_minor_at_active_rows _ hN hl.le
  intro s hs endpt
  simp only [Coarse.allSlabs,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : Real.log n ≤ (356341/8000:ℝ) := by simpa [Coarse.Slab00.desc] using endpt
    exact False.elim (fromEdge.not_ge h)
  · exact slab_of_meshes Coarse.Slab01.desc (fun j => Coarse.Slab01.meshSize[j]!) r01
  · exact slab_of_meshes Coarse.Slab02.desc (fun j => Coarse.Slab02.meshSize[j]!) r02
  · exact slab_of_meshes Coarse.Slab03.desc (fun j => Coarse.Slab03.meshSize[j]!) r03
  · exact slab_of_meshes Coarse.Slab04.desc (fun j => Coarse.Slab04.meshSize[j]!) r04
  · exact slab_of_meshes Coarse.Slab05.desc (fun j => Coarse.Slab05.meshSize[j]!) r05
  · exact slab_of_meshes Coarse.Slab06.desc (fun j => Coarse.Slab06.meshSize[j]!) r06
  · exact slab_of_meshes Coarse.Slab07.desc (fun j => Coarse.Slab07.meshSize[j]!) r07
  · exact slab_of_meshes Coarse.Slab08.desc (fun j => Coarse.Slab08.meshSize[j]!) r08
  · exact slab_of_meshes Coarse.Slab09.desc (fun j => Coarse.Slab09.meshSize[j]!) r09
  · exact slab_of_meshes Coarse.Slab10.desc (fun j => Coarse.Slab10.meshSize[j]!) r10
  · exact slab_of_meshes Coarse.Slab11.desc (fun j => Coarse.Slab11.meshSize[j]!) r11
  · exact slab_of_meshes Coarse.Slab12.desc (fun j => Coarse.Slab12.meshSize[j]!) r12
  · exact slab_of_meshes Coarse.Slab13.desc (fun j => Coarse.Slab13.meshSize[j]!) r13
  · exact slab_of_meshes Coarse.Slab14.desc (fun j => Coarse.Slab14.meshSize[j]!) r14
  · exact slab_of_meshes Coarse.Slab15.desc (fun j => Coarse.Slab15.meshSize[j]!) r15
  · exact slab_of_meshes Coarse.Slab16.desc (fun j => Coarse.Slab16.meshSize[j]!) r16

#print axioms ternary_past_first_table
end GoldbachFinite
