import CoarseAssembly
import VariableMinor
import SuffixTables
import SkipEightEdges
open Real TernaryGoldbach GoldbachEnergy GoldbachBoxes
namespace GoldbachFinite

theorem ternary_past_eight_tables (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    (bg : BinaryGoldbachUpTo 1473734947652)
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
  apply ternary_of_slab_suffix rh grh (H:=136370381323432711327) (B:=1473734947652)
    (by norm_num) (by norm_num) (by norm_num) (by decide) eighth_edge_window bg 8
    (11590476562500001/250000000000000) (by simpa using eighth_edge_lt_log) (by decide +kernel)
  intro s hs
  change s ∈ [Coarse.Slab08.desc, Coarse.Slab09.desc, Coarse.Slab10.desc, Coarse.Slab11.desc, Coarse.Slab12.desc, Coarse.Slab13.desc, Coarse.Slab14.desc, Coarse.Slab15.desc, Coarse.Slab16.desc] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slab_of_meshes Coarse.Slab08.desc (fun j => Coarse.Slab08.meshSize[j]!) r08
  · exact slab_of_meshes Coarse.Slab09.desc (fun j => Coarse.Slab09.meshSize[j]!) r09
  · exact slab_of_meshes Coarse.Slab10.desc (fun j => Coarse.Slab10.meshSize[j]!) r10
  · exact slab_of_meshes Coarse.Slab11.desc (fun j => Coarse.Slab11.meshSize[j]!) r11
  · exact slab_of_meshes Coarse.Slab12.desc (fun j => Coarse.Slab12.meshSize[j]!) r12
  · exact slab_of_meshes Coarse.Slab13.desc (fun j => Coarse.Slab13.meshSize[j]!) r13
  · exact slab_of_meshes Coarse.Slab14.desc (fun j => Coarse.Slab14.meshSize[j]!) r14
  · exact slab_of_meshes Coarse.Slab15.desc (fun j => Coarse.Slab15.meshSize[j]!) r15
  · exact slab_of_meshes Coarse.Slab16.desc (fun j => Coarse.Slab16.meshSize[j]!) r16

#print axioms ternary_past_eight_tables
end GoldbachFinite
