import Conjectures.TriangleLogSaving.Gc06.Lag
import Conjectures.TriangleLogSaving.Gc06.SignedLaw
import Conjectures.TriangleLogSaving.Gc06.Linear
import Conjectures.TriangleLogSaving.Gc06.Street

open Finset
open scoped Classical
noncomputable section
namespace TileC
open Crown

private lemma colVanish {k : ℕ} {v : V k}
    (hs : ∀ x ∈ v.Z, ∀ d ∈ allF v.s, x+d ∈ mirror v.n v.E)
    (z : ℤ) (hz : z ∉ mirror v.n v.E) (i : Fin 4) : v.col i z = 0 := by
  have zero (x : ℤ) (hx : x ∈ v.Z) : ii (full v.s i) (z-x) = 0 := by
    apply ite_eq_right
    intro h
    have hh := hs x hx (z-x) (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    exact hz ((show x+(z-x) = z by omega) ▸ hh)
  rw [V.col,hot,mark,sig,sum_eq_zero (fun x hx => zero x (mem_union_left _ hx)),
    sum_eq_zero (fun x hx => zero x (mem_union_right _ hx)),sub_zero]

private lemma negAll {k : ℕ} {s : Ix k → ℤ} (d : ℤ) (hd : d ∈ allF s) :
    -d ∈ allF s := by
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hd
  obtain ⟨ε,rfl⟩ := full_iff.mp hm
  exact mem_biUnion.mpr ⟨i,hi,full_iff.mpr ⟨_,(tip_neg s i ε).symm⟩⟩

theorem shapeLaw {k N m : ℕ} {v : V k} (h : Ready N m v) :
    ∀ w : ℕ → ℝ, (∀ x ∈ v.E, 0 ≤ w x) →
     ((∀ d ∈ Icc 1 v.n, ∑ x ∈ v.E, lag v.P v.Q d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ v.E, w x = ∑ i, b i * v.panel i x) := by
  intro w hw
  obtain ⟨_,_,hn,_,hz,_,_,_,_,_,hit,he,f,cover⟩ := street h
  let W := liftW v.n v.E w
  have wf (x : ℕ) (hx : x ∈ v.E) : W ((v.n:ℤ)-x) = w x := by
    have hm : (v.n:ℤ)-x ∈ mirror v.n v.E := ⟨x,hx,rfl⟩
    simp [W,liftW,hm,face]
  have w0 (z : ℤ) (hz : z ∉ mirror v.n v.E) : W z = 0 := ite_eq_right hz
  have ws (z : ℤ) (hne : W z ≠ 0) : z ∈ mirror v.n v.E :=
    by_contra fun h' => hne (w0 z h')
  have wp (z : ℤ) : 0 ≤ W z := by
    by_cases hm : z ∈ mirror v.n v.E
    · obtain ⟨x,hx,rfl⟩ := hm
      rw [wf _ hx]
      exact hw x hx
    exact (w0 z hm).symm.le
  have hf : (mirror v.n v.E).Finite := by
    apply ((v.E.finite_toSet).image (fun (x : ℕ) => (v.n:ℤ)-x)).subset
    rintro z ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  have ac : v.A ⊆ v.C := fun _ hx => mem_union_left _ (mem_union_right _ hx)
  have hc : 2 ≤ v.C.card := h.large.trans (h.ab ▸ card_le_card ac)
  have dis : Disjoint v.C v.R :=
    Disjoint.mono_left (subset_insert _ _) (spatial h.toDry).2.1
  have cov : ∃ g : ℤ → ℤ, ∀ t : ℤ, t ∉ allF v.s → ∃ x ∈ v.C,
      x+t ∉ mirror v.n v.E ∧ ∀ y ∈ v.R, t+x-y ∉ allF v.s ∧ g t < g (t+x-y) := by
    refine ⟨f,fun t ht => ?_⟩
    obtain ⟨x,hx,h1,h2⟩ := cover t ht
    exact ⟨x,ac hx,h1,h2⟩
  have law := legal h.big hz (by omega) w v.E (by exact Subset.rfl)
  refine law.trans ((signedLaw h.toDry W ⟨hf.toFinset,fun z hne =>
    hf.mem_toFinset.mpr (ws z hne)⟩).trans ?_)
  refine (signedResolve v.C v.R (allF v.s) v.a (mirror v.n v.E) hc dis h.ares
    h.cres h.divD negAll he hf cov W wp ws).trans ?_
  refine (linear h.toDry W wp).trans ?_
  constructor
  · rintro ⟨b,hb,eq⟩
    exact ⟨b,hb,fun x hx => (wf x hx).symm.trans (eq _)⟩
  rintro ⟨b,hb,eq⟩
  refine ⟨b,hb,fun z => ?_⟩
  by_cases hm : z ∈ mirror v.n v.E
  · obtain ⟨x,hx,rfl⟩ := hm
    exact (wf x hx).trans (eq x hx)
  rw [w0 _ hm]
  exact (sum_eq_zero fun i _ => mul_eq_zero_of_right _ (colVanish hit z hm i)).symm

end TileC
