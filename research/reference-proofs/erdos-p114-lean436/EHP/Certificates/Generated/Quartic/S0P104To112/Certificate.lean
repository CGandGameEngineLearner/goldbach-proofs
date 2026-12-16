module

public import EHP.Certificates.Generated.Quartic.S0P104To112.Chunk02
public import EHP.Certificates.RectangleList

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P104To112

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangleList : List GridRectangle :=
  [rectangle000, rectangle001, rectangle002, rectangle003, rectangle004, rectangle005, rectangle006, rectangle007, rectangle008, rectangle009, rectangle010, rectangle011, rectangle012, rectangle013, rectangle014, rectangle015, rectangle016, rectangle017, rectangle018, rectangle019, rectangle020, rectangle021, rectangle022, rectangle023, rectangle024, rectangle025, rectangle026, rectangle027, rectangle028, rectangle029, rectangle030, rectangle031, rectangle032, rectangle033, rectangle034, rectangle035, rectangle036, rectangle037, rectangle038, rectangle039, rectangle040, rectangle041, rectangle042, rectangle043, rectangle044, rectangle045, rectangle046, rectangle047, rectangle048, rectangle049, rectangle050, rectangle051, rectangle052, rectangle053, rectangle054, rectangle055, rectangle056, rectangle057, rectangle058, rectangle059, rectangle060, rectangle061, rectangle062, rectangle063, rectangle064, rectangle065, rectangle066, rectangle067, rectangle068, rectangle069, rectangle070, rectangle071, rectangle072, rectangle073, rectangle074, rectangle075, rectangle076, rectangle077, rectangle078, rectangle079, rectangle080, rectangle081, rectangle082, rectangle083, rectangle084, rectangle085, rectangle086, rectangle087, rectangle088, rectangle089, rectangle090, rectangle091, rectangle092, rectangle093, rectangle094, rectangle095, rectangle096, rectangle097, rectangle098, rectangle099, rectangle100, rectangle101, rectangle102, rectangle103, rectangle104, rectangle105, rectangle106, rectangle107, rectangle108, rectangle109, rectangle110, rectangle111, rectangle112, rectangle113, rectangle114, rectangle115, rectangle116, rectangle117, rectangle118, rectangle119, rectangle120, rectangle121, rectangle122, rectangle123, rectangle124, rectangle125, rectangle126, rectangle127, rectangle128, rectangle129, rectangle130, rectangle131, rectangle132, rectangle133, rectangle134, rectangle135, rectangle136, rectangle137, rectangle138, rectangle139, rectangle140, rectangle141, rectangle142, rectangle143, rectangle144, rectangle145, rectangle146, rectangle147, rectangle148, rectangle149, rectangle150, rectangle151, rectangle152, rectangle153, rectangle154, rectangle155, rectangle156, rectangle157, rectangle158, rectangle159, rectangle160, rectangle161, rectangle162, rectangle163, rectangle164, rectangle165]

def rectangles : Finset GridRectangle := rectangleList.toFinset

theorem list_valid : ∀ r ∈ rectangleList, r.valid := by
  decide +kernel

theorem list_separated : rectangleList.Pairwise GridRectangle.separated := by
  decide +kernel

theorem list_nodup : rectangleList.Nodup := by
  decide +kernel

theorem rectangles_valid : ∀ r ∈ rectangles, r.valid := rectangleList_valid rectangleList list_valid

theorem rectangles_separated : ∀ r ∈ rectangles, ∀ s ∈ rectangles, r ≠ s → r.separated s :=
  rectangleList_separated rectangleList list_separated

theorem list_checked : ∀ r ∈ rectangleList, quarticRectangleCheck TrigTable.entry input r = true := by
  unfold rectangleList
  exact List.forall_mem_cons.mpr ⟨checked000, List.forall_mem_cons.mpr ⟨checked001, List.forall_mem_cons.mpr ⟨checked002, List.forall_mem_cons.mpr ⟨checked003, List.forall_mem_cons.mpr ⟨checked004, List.forall_mem_cons.mpr ⟨checked005, List.forall_mem_cons.mpr ⟨checked006, List.forall_mem_cons.mpr ⟨checked007, List.forall_mem_cons.mpr ⟨checked008, List.forall_mem_cons.mpr ⟨checked009, List.forall_mem_cons.mpr ⟨checked010, List.forall_mem_cons.mpr ⟨checked011, List.forall_mem_cons.mpr ⟨checked012, List.forall_mem_cons.mpr ⟨checked013, List.forall_mem_cons.mpr ⟨checked014, List.forall_mem_cons.mpr ⟨checked015, List.forall_mem_cons.mpr ⟨checked016, List.forall_mem_cons.mpr ⟨checked017, List.forall_mem_cons.mpr ⟨checked018, List.forall_mem_cons.mpr ⟨checked019, List.forall_mem_cons.mpr ⟨checked020, List.forall_mem_cons.mpr ⟨checked021, List.forall_mem_cons.mpr ⟨checked022, List.forall_mem_cons.mpr ⟨checked023, List.forall_mem_cons.mpr ⟨checked024, List.forall_mem_cons.mpr ⟨checked025, List.forall_mem_cons.mpr ⟨checked026, List.forall_mem_cons.mpr ⟨checked027, List.forall_mem_cons.mpr ⟨checked028, List.forall_mem_cons.mpr ⟨checked029, List.forall_mem_cons.mpr ⟨checked030, List.forall_mem_cons.mpr ⟨checked031, List.forall_mem_cons.mpr ⟨checked032, List.forall_mem_cons.mpr ⟨checked033, List.forall_mem_cons.mpr ⟨checked034, List.forall_mem_cons.mpr ⟨checked035, List.forall_mem_cons.mpr ⟨checked036, List.forall_mem_cons.mpr ⟨checked037, List.forall_mem_cons.mpr ⟨checked038, List.forall_mem_cons.mpr ⟨checked039, List.forall_mem_cons.mpr ⟨checked040, List.forall_mem_cons.mpr ⟨checked041, List.forall_mem_cons.mpr ⟨checked042, List.forall_mem_cons.mpr ⟨checked043, List.forall_mem_cons.mpr ⟨checked044, List.forall_mem_cons.mpr ⟨checked045, List.forall_mem_cons.mpr ⟨checked046, List.forall_mem_cons.mpr ⟨checked047, List.forall_mem_cons.mpr ⟨checked048, List.forall_mem_cons.mpr ⟨checked049, List.forall_mem_cons.mpr ⟨checked050, List.forall_mem_cons.mpr ⟨checked051, List.forall_mem_cons.mpr ⟨checked052, List.forall_mem_cons.mpr ⟨checked053, List.forall_mem_cons.mpr ⟨checked054, List.forall_mem_cons.mpr ⟨checked055, List.forall_mem_cons.mpr ⟨checked056, List.forall_mem_cons.mpr ⟨checked057, List.forall_mem_cons.mpr ⟨checked058, List.forall_mem_cons.mpr ⟨checked059, List.forall_mem_cons.mpr ⟨checked060, List.forall_mem_cons.mpr ⟨checked061, List.forall_mem_cons.mpr ⟨checked062, List.forall_mem_cons.mpr ⟨checked063, List.forall_mem_cons.mpr ⟨checked064, List.forall_mem_cons.mpr ⟨checked065, List.forall_mem_cons.mpr ⟨checked066, List.forall_mem_cons.mpr ⟨checked067, List.forall_mem_cons.mpr ⟨checked068, List.forall_mem_cons.mpr ⟨checked069, List.forall_mem_cons.mpr ⟨checked070, List.forall_mem_cons.mpr ⟨checked071, List.forall_mem_cons.mpr ⟨checked072, List.forall_mem_cons.mpr ⟨checked073, List.forall_mem_cons.mpr ⟨checked074, List.forall_mem_cons.mpr ⟨checked075, List.forall_mem_cons.mpr ⟨checked076, List.forall_mem_cons.mpr ⟨checked077, List.forall_mem_cons.mpr ⟨checked078, List.forall_mem_cons.mpr ⟨checked079, List.forall_mem_cons.mpr ⟨checked080, List.forall_mem_cons.mpr ⟨checked081, List.forall_mem_cons.mpr ⟨checked082, List.forall_mem_cons.mpr ⟨checked083, List.forall_mem_cons.mpr ⟨checked084, List.forall_mem_cons.mpr ⟨checked085, List.forall_mem_cons.mpr ⟨checked086, List.forall_mem_cons.mpr ⟨checked087, List.forall_mem_cons.mpr ⟨checked088, List.forall_mem_cons.mpr ⟨checked089, List.forall_mem_cons.mpr ⟨checked090, List.forall_mem_cons.mpr ⟨checked091, List.forall_mem_cons.mpr ⟨checked092, List.forall_mem_cons.mpr ⟨checked093, List.forall_mem_cons.mpr ⟨checked094, List.forall_mem_cons.mpr ⟨checked095, List.forall_mem_cons.mpr ⟨checked096, List.forall_mem_cons.mpr ⟨checked097, List.forall_mem_cons.mpr ⟨checked098, List.forall_mem_cons.mpr ⟨checked099, List.forall_mem_cons.mpr ⟨checked100, List.forall_mem_cons.mpr ⟨checked101, List.forall_mem_cons.mpr ⟨checked102, List.forall_mem_cons.mpr ⟨checked103, List.forall_mem_cons.mpr ⟨checked104, List.forall_mem_cons.mpr ⟨checked105, List.forall_mem_cons.mpr ⟨checked106, List.forall_mem_cons.mpr ⟨checked107, List.forall_mem_cons.mpr ⟨checked108, List.forall_mem_cons.mpr ⟨checked109, List.forall_mem_cons.mpr ⟨checked110, List.forall_mem_cons.mpr ⟨checked111, List.forall_mem_cons.mpr ⟨checked112, List.forall_mem_cons.mpr ⟨checked113, List.forall_mem_cons.mpr ⟨checked114, List.forall_mem_cons.mpr ⟨checked115, List.forall_mem_cons.mpr ⟨checked116, List.forall_mem_cons.mpr ⟨checked117, List.forall_mem_cons.mpr ⟨checked118, List.forall_mem_cons.mpr ⟨checked119, List.forall_mem_cons.mpr ⟨checked120, List.forall_mem_cons.mpr ⟨checked121, List.forall_mem_cons.mpr ⟨checked122, List.forall_mem_cons.mpr ⟨checked123, List.forall_mem_cons.mpr ⟨checked124, List.forall_mem_cons.mpr ⟨checked125, List.forall_mem_cons.mpr ⟨checked126, List.forall_mem_cons.mpr ⟨checked127, List.forall_mem_cons.mpr ⟨checked128, List.forall_mem_cons.mpr ⟨checked129, List.forall_mem_cons.mpr ⟨checked130, List.forall_mem_cons.mpr ⟨checked131, List.forall_mem_cons.mpr ⟨checked132, List.forall_mem_cons.mpr ⟨checked133, List.forall_mem_cons.mpr ⟨checked134, List.forall_mem_cons.mpr ⟨checked135, List.forall_mem_cons.mpr ⟨checked136, List.forall_mem_cons.mpr ⟨checked137, List.forall_mem_cons.mpr ⟨checked138, List.forall_mem_cons.mpr ⟨checked139, List.forall_mem_cons.mpr ⟨checked140, List.forall_mem_cons.mpr ⟨checked141, List.forall_mem_cons.mpr ⟨checked142, List.forall_mem_cons.mpr ⟨checked143, List.forall_mem_cons.mpr ⟨checked144, List.forall_mem_cons.mpr ⟨checked145, List.forall_mem_cons.mpr ⟨checked146, List.forall_mem_cons.mpr ⟨checked147, List.forall_mem_cons.mpr ⟨checked148, List.forall_mem_cons.mpr ⟨checked149, List.forall_mem_cons.mpr ⟨checked150, List.forall_mem_cons.mpr ⟨checked151, List.forall_mem_cons.mpr ⟨checked152, List.forall_mem_cons.mpr ⟨checked153, List.forall_mem_cons.mpr ⟨checked154, List.forall_mem_cons.mpr ⟨checked155, List.forall_mem_cons.mpr ⟨checked156, List.forall_mem_cons.mpr ⟨checked157, List.forall_mem_cons.mpr ⟨checked158, List.forall_mem_cons.mpr ⟨checked159, List.forall_mem_cons.mpr ⟨checked160, List.forall_mem_cons.mpr ⟨checked161, List.forall_mem_cons.mpr ⟨checked162, List.forall_mem_cons.mpr ⟨checked163, List.forall_mem_cons.mpr ⟨checked164, List.forall_mem_cons.mpr ⟨checked165, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem rectangles_checked : ∀ r ∈ rectangles, quarticRectangleCheck TrigTable.entry input r = true :=
  rectangleList_checked TrigTable.entry input rectangleList list_checked

theorem total_area : (29 / 20 : ℚ) < input.gamma * (3 * (333 / 106) / 32768) *
    ∑ r ∈ rectangles, r.areaUnits := by
  rw [rectangles, rectangleList_sum rectangleList list_nodup]
  decide +kernel

theorem deficit_bound (ζ w₀ : ℂ) (hζ : parameterBox.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ)) :=
  quarticAdaptive_sound TrigTable.entry TrigTable.valid parameterBox 60 input input_checked
    rectangles rectangles_valid rectangles_separated rectangles_checked total_area ζ w₀ hζ hζ0

theorem closed_parameter_bound (t : ℝ)
    (ht : t ∈ Set.Icc ((104 : ℝ) / 128) ((112 : ℝ) / 128)) (w₀ : ℂ)
    (hζ0 : quarticChartValue 0 t ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖quarticChartValue 0 t‖))) *
      affineLineDeficit (quarticCentered (quarticChartValue 0 t)) w₀
        (quarticChartValue 0 t / (‖quarticChartValue 0 t‖ : ℂ)) :=
  deficit_bound _ w₀ (quarticChartBox_correct 0 (quarticParameterRange 104 112) 60 t
    (quarticParameterRange_correct 104 112 t (by simpa using ht))) hζ0

end EHP.QuarticCertificates.S0P104To112
