import Conjectures.LanglandsBridges.Assembly.StabAssembly
namespace V1Assembly.TraceRoute
set_option maxHeartbeats 1400000

theorem weylRange {R G H : Type} [Group R] [Group G] [Group H]
    (P : Subgroup G) (q : ↥P →* H) (ι : R →* ↥P) (ker : ι.range = q.ker)
    (x y : G) (a b : ↥P) (eq : x = a.val * y * b.val) :
    let e := P.subtype.comp ι
    let T := fun w => (q.comp (stabInto P e w)).range
    ∀ t : H, t ∈ T x ↔ (q a)⁻¹ * t * q a ∈ T y := by
  intro e T
  have forward (u v : G) (c d : ↥P) (h : u = c.val * v * d.val) (t : H)
      (ht : t ∈ T u) : (q c)⁻¹ * t * q c ∈ T v := by
    obtain ⟨r,rfl⟩ := ht
    have hr : d * ι r.val * d⁻¹ ∈ ι.range := by
      have hq : ι r.val ∈ q.ker := ker ▸ (show ι r.val ∈ ι.range from ⟨_,rfl⟩)
      change q (ι r.val) = 1 at hq
      rw [ker]
      change q _ = 1
      simp [hq]
    obtain ⟨s,hs⟩ := hr
    have hm : (c⁻¹ * stabInto P e u r * c).val = v * e s * v⁻¹ := by
      have hs' : e s = d.val * e r.val * d.val⁻¹ := congrArg P.subtype hs
      change c.val⁻¹ * (u * e r.val * u⁻¹) * c.val = _
      rw [hs']
      generalize e r.val = g
      rw [h]
      group
    have hv : s ∈ orbitStab P e v := by
      rw [mem_orbitStab,← hm]
      exact Subtype.property _
    have he : stabInto P e v ⟨s,hv⟩ = c⁻¹ * stabInto P e u r * c := Subtype.ext hm.symm
    refine ⟨⟨s,hv⟩,?_⟩
    simp only [MonoidHom.comp_apply,he,map_mul,map_inv]
  intro t
  refine ⟨forward x y a b eq t,fun ht => ?_⟩
  have rev : y = (a⁻¹).val * x * (b⁻¹).val := by
    change y = a.val⁻¹ * x * b.val⁻¹
    rw [eq]
    group
  simpa [mul_assoc] using forward y x a⁻¹ b⁻¹ rev _ ht

#print axioms weylRange
end V1Assembly.TraceRoute
