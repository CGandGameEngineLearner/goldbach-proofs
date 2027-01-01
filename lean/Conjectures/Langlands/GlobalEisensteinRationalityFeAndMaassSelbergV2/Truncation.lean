import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Window

namespace Packet.Slices
open GlobalSeries GlobalEis AdelicHN
open scoped Classical
noncomputable section
variable {D G I : Type} [AddCommGroup D] [Module ℂ D]
  {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}
  (A : Slices D G h w U)
  {J : G → Type} {lift : I → G → G} {tw : Family G} {move : ∀ g, J g → G}

def transient (b : ℤ) (x : D) :=
  ∃ y, A.sys.good.mkQ y ∈ A.sys.outgoing ∧
    ∀ g, h g < b → A.view (x-y) g + A.M (x-y) g = 0

set_option maxHeartbeats 600000 in
theorem truncate (b : ℤ) (hb : b ≤ 0)
    (van : ∀ e f, f ∈ U e → ∀ n g, n+h g ≤ b → A.M (A.packet f n) g = 0) :
    ∀ x, A.transient b x := by
  apply A.on_packets
  · exact ⟨0,by simp,by simp⟩
  · rintro x y ⟨u,hu,hu'⟩ ⟨v,hv,hv'⟩
    refine ⟨u+v,by rw [map_add]; exact Submodule.add_mem _ hu hv,fun g hg => ?_⟩
    rw [add_sub_add_comm,map_add,map_add,Pi.add_apply,Pi.add_apply,add_add_add_comm,
      hu' g hg,hv' g hg,add_zero]
  · rintro c x ⟨y,hy,hy'⟩
    refine ⟨c • y,by rw [map_smul]; exact Submodule.smul_mem _ _ hy,fun g hg => ?_⟩
    rw [← smul_sub,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,← smul_add,hy' g hg,smul_zero]
  intro e f hf n
  by_cases hn : n < b
  · exact ⟨_,A.negative hf (hn.le.trans hb),by simp⟩
  let v : ℤ → G → ℂ := fun i g => A.M (A.packet f (n+i-h g)) g
  have hv (i) : v i ∈ U (!e) := A.reflected e f hf _
  let S := Finset.Ioo (b-n) b
  let y := ∑ i ∈ S, A.packet (v i) i
  refine ⟨y,?_,fun g hg => ?_⟩
  · unfold y
    rw [map_sum]
    exact A.sys.outgoing.sum_mem fun i hi => A.negative (hv i) ((Finset.mem_Ioo.mp hi).2.le.trans hb)
  have hy : A.M y g = 0 := by
    rw [show y = ∑ i ∈ S, A.packet (v i) i from rfl,map_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have := (Finset.mem_Ioo.mp hi).2
    exact van _ _ (hv i) i g (by omega)
  have he : A.view y g = A.M (A.packet f n) g := by
    unfold y
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single (h g)]
    · rw [A.cut _ _ (hv _),ite_eq_left rfl]
      simp only [v,add_sub_cancel_right]
    · intro i _ hi
      rw [A.cut _ _ (hv i),ite_eq_right (Ne.symm hi)]
    · intro hi
      have : ¬ (b-n < h g ∧ h g < b) := mt Finset.mem_Ioo.mpr hi
      rw [A.cut _ _ (hv _),ite_eq_left rfl]
      simp only [v,add_sub_cancel_right]
      exact van _ _ hf n g (by omega)
  rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,hy,he,A.cut _ _ hf,ite_eq_right (by omega : h g ≠ n)]
  abel

lemma killed (hm : A.Matches lift tw move) (hw : ∀ g, w g ≠ 0) (x : D) (hx : A.E x = 0) :
    x ∈ A.sys.good := by
  apply A.sys.null_good
  rw [← map_neg,A.dual,map_neg]
  funext g
  have he := hm.2.2 x g
  simp only [hx,Pi.zero_apply,mean,tsum_zero,mul_zero] at he
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ((mul_eq_zero.mp he.symm).resolve_left (hw g)))

def toModel (hm : A.Matches lift tw move)
    (hw : ∀ g, w g ≠ 0) (low : ∀ e f, f ∈ U e → lower h lift tw f)
    (fin : ∀ e, FiniteDimensional ℂ (U e)) (core : A.sys.FiniteCore) :
    Model D G h w U where
  sys := A.sys
  core := core
  d := A.d
  hd := A.hd
  a := A.a
  ha := A.ha
  unit := A.unit
  view := A.view
  faithful := A.faithful
  E := A.E
  M := A.M
  link := fun _ _ => A.link
  compact := fun x g => A.compact g x
  outgoing := fun x g => A.outgoing hm low g x
  packet := A.packet
  cut := A.cut
  period := A.period
  reflected := A.reflected
  detect := fun e => by have := fin e; exact eval_set _
  weight := hw

variable {R : Type} [CommRing R] {m : ℕ} {h₀ : Big m R → ℤ} {w₀ : Big m R → ℂ}
  {V : Bool → Submodule ℂ (Big m R → ℂ)} (B : Slices D (Big m R) h₀ w₀ V)
  {Γ K : Subgroup (Big m R)} {lift₀ : I → Big m R → Big m R} {tw₀ : Family (Big m R)}

abbrev shifts (Γ K : Subgroup (Big m R)) (g : Big m R)
    (x : radical R (m+m) m ⧸ averageGroup Γ K (radical R (m+m) m) g) := x.out.val * g

theorem finite_core (hm : B.Matches lift₀ tw₀ (shifts Γ K))
    (hw : ∀ g, w₀ g ≠ 0) (low : ∀ e f, f ∈ V e → lower h₀ lift₀ tw₀ f)
    (fin : ∀ e, FiniteDimensional ℂ (V e)) (deep : deepCover Γ K h₀)
    (laws : ∀ x, ShiftSpace.autoLaws Γ K (B.E x)) : B.sys.FiniteCore := by
  obtain ⟨b,hb,van⟩ := B.vanish hm hw low fin
  apply B.sys.core_by_truncation deep (B.finite_window fin) B.E (B.killed hm hw) laws b
  intro x
  obtain ⟨y,hy,hy'⟩ := B.truncate b hb van x
  refine ⟨y,hy,fun g hg => ?_⟩
  exact (hm.2.2 (x-y) g).trans (by rw [hy' g hg,mul_zero])

theorem solve (hm : B.Matches lift₀ tw₀ (shifts Γ K))
    (hw : ∀ g, w₀ g ≠ 0) (low : ∀ e f, f ∈ V e → lower h₀ lift₀ tw₀ f)
    (fin : ∀ e, FiniteDimensional ℂ (V e)) (deep : deepCover Γ K h₀)
    (laws : ∀ x, ShiftSpace.autoLaws Γ K (B.E x)) :
    ∃ Q : Polynomial ℂ, (∀ z : ℂ, z ≠ 0 → starRingEnd ℂ z = z⁻¹ → Q.eval z ≠ 0) ∧
      ∀ e f, f ∈ V e → pairing Q h₀ lift₀ tw₀ w₀ (shifts Γ K) (V (!e)) f := by
  let A := B.toModel hm hw low fin (B.finite_core hm hw low fin deep laws)
  have ha : A.Matches lift₀ tw₀ (shifts Γ K) := hm
  obtain ⟨Q,hQ,hq⟩ := A.denominator
  exact ⟨Q,hQ,fun _ _ hf => A.to_pairing ha hq hf⟩

end
end Packet.Slices