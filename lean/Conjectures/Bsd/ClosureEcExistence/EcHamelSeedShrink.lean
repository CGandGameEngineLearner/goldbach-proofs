import Conjectures.Bsd.ClosureEcExistence.EcHamelTransfer

open scoped BigOperators

noncomputable section

namespace Conjectures.Bsd.SeedEc.Transfer

theorem shrink_bar_ok {S : AddSubgroup Pt} {ι : Type} [Finite ι] (gen : ι → Z)
    (hgen : AddSubgroup.closure (Set.range gen) = S.comap pr) :
    ∃ M : ℕ, 0 < M ∧ ∀ z, pr z ∈ S.map (nsmulAddMonoidHom M) → pr (bar z) = 0 := by
  classical
  let := Fintype.ofFinite ι
  choose m hmpos hm using fun i : ι => hamel_exists.some.tors (gen i)
  change ∀ i, pr (m i • bar (gen i)) = 0 at hm
  let M : ℕ := ∏ i, m i
  have hM : 0 < M := Finset.prod_pos fun i _ => hmpos i
  have hg (i : ι) : pr (M • bar (gen i)) = 0 := by
    have hd : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    obtain ⟨a,ha⟩ := hd
    rw [ha,mul_nsmul,map_nsmul,hm i,smul_zero]
  let G : Z →+ Pt := (nsmulAddMonoidHom M).comp (pr.comp bar)
  have hle : AddSubgroup.closure (Set.range gen) ≤ G.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    change M • pr (bar (gen i)) = 0
    rw [← map_nsmul]
    exact hg i
  have hzero (z : Z) (hz : pr z ∈ S) : pr (M • bar z) = 0 := by
    have hz' : z ∈ AddSubgroup.closure (Set.range gen) := by
      rw [hgen]
      exact hz
    have hh := hle hz'
    change M • pr (bar z) = 0 at hh
    simpa only [map_nsmul] using hh
  refine ⟨M,hM,?_⟩
  intro z hz
  obtain ⟨P,hP,hEq⟩ := hz
  let u := P.up
  have hup : pr u = P := up_pr P
  change M • P = pr z at hEq
  have hp0 : pr (z - M • u) = 0 := by
    rw [map_sub,map_nsmul,hup,hEq,sub_self]
  have hu : pr (M • bar u) = 0 := hzero u (by rw [hup]; exact hP)
  calc
    pr (bar z) = pr (bar (z-M•u) + bar (M•u)) := by
      rw [← map_add,sub_add_cancel]
    _ = 0 := by rw [map_add,new_period hp0,hp0,map_nsmul,hu,zero_add]

end Conjectures.Bsd.SeedEc.Transfer
