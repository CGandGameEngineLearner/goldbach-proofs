import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.RadcomMegaC07C08

/- The composition and joint law lemmas adapt my L-bsd-closure-label-triangle-api. -/
namespace ProductPowers

variable {R : Type*} [Ring R] [MetricSpace R] {α β γ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem comp (L : Label R α) {f : α → β} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (L.map f).map g = L.map (g ∘ f) := by
  apply Label.ext
  intro s hs
  simp [Label.map, hf, hg, hg.comp hf, Label.mapMeasurable, Label.ofEvent, hs,
    hg hs, Set.preimage_comp]

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem couple [Mul β] [MeasurableMul₂ β] (J : Label R α)
    {a b c : α → β} (ha : Measurable a) (hb : Measurable b)
    (h : ∀ x, a x * b x = c x) :
    Label.IsProd (J.map a) (J.map b) (J.map c) := by
  let t := fun x => (a x,b x)
  have ht : Measurable t := ha.prodMk hb
  refine ⟨J.map t, ?_, ?_, ?_⟩
  · unfold Label.fst
    rw [comp _ ht measurable_fst]
    rfl
  · unfold Label.snd
    rw [comp _ ht measurable_snd]
    rfl
  · rw [comp _ ht measurable_mul]
    exact congrArg J.map (funext h)

theorem idmap (L : Label R α) : L.map (fun x => x) = L := by
  apply Label.ext
  intro s hs
  simp [Label.map, (show Measurable (fun x : α => x) from measurable_id), Label.mapMeasurable, Label.ofEvent, hs]

theorem fixed (L : Label R α) (x : β) : L.map (fun _ => x) = Label.const R x := by
  apply Label.ext
  intro s hs
  by_cases hx : x ∈ s <;>
    simp [Label.map, measurable_const,Label.mapMeasurable, Label.ofEvent,Label.const, hs,
      hx,L.event_univ]

private lemma swap {R : Type*} [Ring R] [MetricSpace R] {G : Type} [CommGroup G]
    [MeasurableSpace G] [MeasurableMul₂ G] {L M N : Label R G}
    (h : Label.IsProd L M N) : Label.IsProd M L N := by
  obtain ⟨J,rfl,rfl,rfl⟩ := h
  exact couple J measurable_snd measurable_fst (fun x => mul_comm _ _)

end ProductPowers
open ProductPowers

theorem Conjectures.Bsd.ClosureLabelIsprodPowerCommApi : (((∀ {R : Type} [Ring R] [MetricSpace R] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (n m : ℕ), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map fun x => x ^ n) (L.map fun x => x ^ m) (L.map fun x => x ^ (n + m))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L (L.map Inv.inv) (Conjectures.Bsd.RadcomMegaC07C08.Label.const R 1)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map Inv.inv) L (Conjectures.Bsd.RadcomMegaC07C08.Label.const R 1)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (n : ℕ), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L (L.map fun x => x ^ n) (L.map fun x => x ^ (n + 1))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (n : ℕ), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map fun x => x ^ n) L (L.map fun x => x ^ (n + 1))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a : G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map (a * ·)) (Conjectures.Bsd.RadcomMegaC07C08.Label.const R a⁻¹) (L.map fun x => a * x * a⁻¹)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a : G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.const R a) (L.map (· * a⁻¹)) (L.map fun x => a * x * a⁻¹))) ∧ (∀ {R : Type} [Ring R] [MetricSpace R] {G : Type} [CommGroup G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd M L N) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} {G : Type} [CommGroup G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * X).End G) (U : Conjectures.Bsd.RadcomMegaC07C08.Label X.End G), L.Splits U → (Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L (U.tensorRight X) (U.tensorLeft X)) ∧ (Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map Inv.inv) (U.tensorLeft X) (U.tensorRight X)) ∧ (Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (U.tensorLeft X) ((U.tensorRight X).map Inv.inv) L)))) := by
  constructor
  · intro R _ _ G _ _ _ _
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro L n m
      exact couple L (by fun_prop) (by fun_prop) (fun x => (pow_add x n m).symm)
    · intro L
      simpa only [idmap,fixed] using couple L (a:=fun x => x) (b:=Inv.inv)
        (c:=fun _ => 1) measurable_id measurable_inv (fun x => mul_inv_cancel x)
    · intro L
      simpa only [idmap,fixed] using couple L (a:=Inv.inv) (b:=fun x => x)
        (c:=fun _ => 1) measurable_inv measurable_id (fun x => inv_mul_cancel x)
    · intro L n
      simpa only [idmap] using couple L (a:=fun x => x) (b:=fun x => x^n)
        (c:=fun x => x^(n+1)) measurable_id (by fun_prop) (fun x => (pow_succ' x n).symm)
    · intro L n
      simpa only [idmap] using couple L (a:=fun x => x^n) (b:=fun x => x)
        (c:=fun x => x^(n+1)) (by fun_prop) measurable_id (fun x => (pow_succ x n).symm)
    · intro L a
      simpa only [fixed] using couple L (a:=fun x => a*x) (b:=fun _ => a⁻¹)
        (c:=fun x => a*x*a⁻¹) (by fun_prop) measurable_const (fun x => rfl)
    · intro L a
      simpa only [fixed] using couple L (a:=fun _ => a) (b:=fun x => x*a⁻¹)
        (c:=fun x => a*x*a⁻¹) measurable_const (by fun_prop) (fun x => (mul_assoc _ _ _).symm)
  refine ⟨fun {_} _ _ {_} _ _ _ _ {_ _ _} => swap,?_⟩
  intro C _ _ _ X G _ _ _ _ L U h
  change Label.IsProd (U.tensorRight X) L (U.tensorLeft X) at h
  refine ⟨swap h,?_⟩
  generalize U.tensorRight X = A, U.tensorLeft X = B at *
  obtain ⟨J,rfl,rfl,rfl⟩ := h
  unfold Label.fst Label.snd
  rw [comp _ measurable_fst measurable_inv,comp _ measurable_snd measurable_inv]
  constructor
  · exact couple J (measurable_inv.comp measurable_snd) measurable_mul
      (fun x => by simp [mul_comm])
  exact couple J measurable_mul (measurable_inv.comp measurable_fst)
    (fun x => by simp [mul_comm])
