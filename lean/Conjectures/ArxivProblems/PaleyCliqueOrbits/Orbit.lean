import Mathlib
import Conjectures.ArxivProblems.CyclotomicCliqueCompletion
import Conjectures.ArxivProblems.PaleyCliqueOrbits.Lift

/-!
# Classification after concentration

Use the approved cyclotomic completion theorem on a line and account
for the marked point. The two resulting similarity orbits are distinct
even under injective endomorphisms of the graph.
-/

/-! Square similarities preserve closed common neighbourhoods. -/

noncomputable section
namespace PaleyEdge

open OrbitCompletion Finset
open scoped Classical

variable {E : Type*} [Field E] {S T U : Finset E} {x y b c : E}
  {p n q d : ℕ}

def Closed (S : Finset E) : Prop := ∀ z, z ∈ S ↔ ∀ x ∈ S, Power 2 (z-x)

def Target (q : ℕ) (S : Finset E) : Prop := Closed S ∧ 2*S.card = q + q % 4

def sim (b c x : E) : E := b+c*x

def Copy (S T : Finset E) : Prop :=
  ∃ b c : E, c ≠ 0 ∧ Power 2 c ∧ S = T.image (sim b c)

lemma unit_power : Power 2 (1:E) := ⟨1,one_pow _⟩

lemma power_sq (x : E) : Power 2 x ↔ IsSquare x := by
  rw [isSquare_iff_exists_sq]
  exact exists_congr (fun _ => eq_comm)

lemma sim_inj (hc : c ≠ 0) (b : E) : Function.Injective (sim b c) :=
  fun _ _ h => mul_left_cancel₀ hc (add_left_cancel h)

lemma sim_right (hc : c ≠ 0) (b : E) : Function.Surjective (sim b c) := by
  intro z
  refine ⟨(z-b)/c,?_⟩
  rw [sim,mul_div_cancel₀ _ hc,add_sub_cancel]

lemma sim_diff (b c x y : E) : sim b c x - sim b c y = c*(x-y) := by
  rw [sim,sim,add_sub_add_left_eq_sub,mul_sub]

lemma sim_power (h : Power 2 c) (hc : c ≠ 0) (b x y : E) :
    Power 2 (sim b c x - sim b c y) ↔ Power 2 (x-y) := by
  rw [sim_diff]
  refine ⟨fun he => ?_,h.mul⟩
  simpa [hc] using he.div h

namespace Copy

theorem refl (S : Finset E) : Copy S S := by
  refine ⟨0,1,one_ne_zero,unit_power,?_⟩
  simp [show sim (0:E) 1 = id from funext fun x => by simp [sim]]

theorem symm (h : Copy S T) : Copy T S := by
  obtain ⟨u,v,hv,hs,rfl⟩ := h
  refine ⟨-u/v,1/v,div_ne_zero one_ne_zero hv,unit_power.div hs,?_⟩
  have he : sim (-u/v) (1/v) ∘ sim u v = id := by
    ext x
    simp only [Function.comp_apply,sim,id_eq]
    field_simp
    ring
  rw [image_image,he,image_id]

theorem trans (h : Copy S T) (h' : Copy T U) : Copy S U := by
  obtain ⟨a,r,hr,ha,rfl⟩ := h
  obtain ⟨u,v,hv,hu,rfl⟩ := h'
  refine ⟨a+r*u,r*v,mul_ne_zero hr hv,ha.mul hu,?_⟩
  rw [image_image]
  apply image_congr
  intro z _
  simp only [Function.comp_apply,sim]
  ring

theorem card (h : Copy S T) : S.card = T.card := by
  obtain ⟨u,v,hv,_,rfl⟩ := h
  exact card_image_of_injective _ (sim_inj hv u)

theorem closed (h : Copy S T) (hT : Closed T) : Closed S := by
  obtain ⟨u,v,hv,hs,rfl⟩ := h
  intro z
  obtain ⟨w,rfl⟩ := sim_right hv u z
  have he : sim u v w ∈ T.image (sim u v) ↔ w ∈ T := by
    refine ⟨fun h => ?_,mem_image_of_mem _⟩
    obtain ⟨x,hx,h⟩ := mem_image.mp h
    rwa [← sim_inj hv u h]
  rw [he,hT w]
  simp only [forall_mem_image,sim_power hs hv]

theorem target (h : Copy S T) (hT : Target q T) : Target q S :=
  ⟨h.closed hT.1,by rw [h.card,hT.2]⟩

end Copy

lemma Closed.of_completion {k : ℕ} (h : Completion 2 d k S T) : Closed T := by
  refine fun z => ⟨h.2.2.2.1 z,fun hz => (h.2.2.2.2 z).mpr ?_⟩
  exact fun x hx => hz x (h.2.1 hx)

lemma Closed.edge (h : Closed S) (hx : x ∈ S) (hy : y ∈ S) :
    Power 2 (x-y) := (h x).mp hx _ hy

variable [Fintype E] [Fact p.Prime] [CharP E p] {u : E}

lemma Closed.turned (h : Closed S) (R : Data E p n 2 d)
    (hu : u ∈ S) (hs : Power 2 c) (hc : c ≠ 0) (b : E) :
    Closed (S.image (turn u b c)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact R.push hs hu (fun _ hx => h.edge hx hu) (fun _ hx => h.edge hv hx) b
  intro hz
  have hb : b ∈ S.image (turn u b c) := by
    simpa [turn] using mem_image_of_mem (turn u b c) hu
  have hback : ∀ y ∈ S.image (turn u b c), Power 2 (y-b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [turn,add_sub_cancel_left]
    exact hs.div (h.edge hx hu)
  refine mem_image.mpr ⟨turn b u c z, (h _).mpr ?_, turn_twice hc b u z⟩
  intro x hx
  have hp := R.push hs hb hback hz u _ (mem_image_of_mem _ (mem_image_of_mem _ hx))
  rwa [turn_twice hc] at hp

lemma Target.turned (h : Target q S) (R : Data E p n 2 d)
    (hu : u ∈ S) (hs : Power 2 c) (hc : c ≠ 0) (b : E) :
    Target q (S.image (turn u b c)) :=
  ⟨h.1.turned R hu hs hc b,by rw [card_image_of_injective _ (turn_inj hc _ _),h.2]⟩

end PaleyEdge

end

/-! The closed cliques in a chart with a large intersection on the base line. -/

noncomputable section
namespace PaleyEdge

open OrbitCompletion Finset
open scoped Classical

variable {E : Type*} [Field E] [Fintype E] {p n q d : ℕ}
  {x y u v b c : E} {S T : Finset E}

/-- The usual line model and its turn at one of the exterior vertices. -/
def direct (q d : ℕ) (u : E) :=
  extendBy (insert u (block q 2 u)) (u^q) d

def curved (q d : ℕ) (u : E) :=
  (direct q d u).image (turn u 0 1)

lemma anchor (q d : ℕ) (u : E) : u ∈ direct q d u := by
  simp [direct,extendBy]
  split <;> simp

variable [Fact p.Prime] [CharP E p] (R : Data E p n 2 d)

include R

omit [CharP E p] in
lemma ordinary : ¬ Special p d := by
  obtain ⟨_,_,hd,he⟩ := R
  rintro ⟨j,hj,h⟩
  have hp := (Fact.out : p.Prime)
  have hx : p ∣ d-1 := by rw [h]; exact dvd_pow_self _ hj.ne'
  have hn : 0 < n := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at he
    omega
  have hv : p ∣ p^n := dvd_pow_self _ hn.ne'
  rw [show p^n = 2*(d-1)+1 by omega] at hv
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hx 2)).mp hv)

omit [Fact p.Prime] in
lemma two_unit : (2:E) ≠ 0 := by
  have h := congrArg (fun a : ℕ => (a:E)) R.split
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,CharP.cast_eq_zero E p,
    zero_pow R.npos.ne',Nat.cast_one,zero_add,Nat.cast_ofNat] at h
  exact left_ne_zero_of_mul_eq_one h

lemma ordinary_size : 2 * size E p d = p^n + p^n % 4 := by
  rw [size,ite_eq_right (ordinary R)]
  have h := R.split
  rcases Nat.even_or_odd d with he|he
  · rw [ite_eq_left (he.neg_one_pow)]
    obtain ⟨a,ha⟩ := he
    omega
  have h₀ : (-1:E) ≠ 1 := by
    intro h₀
    apply two_unit R
    linear_combination -h₀
  rw [he.neg_one_pow,ite_eq_right h₀]
  obtain ⟨a,ha⟩ := he
  omega

theorem seed_completion (hu : u^p^n ≠ u) :
    Completion 2 d (size E p d) (insert u (block (p^n) 2 u)) (direct (p^n) d u) := by
  simpa only [direct,ite_eq_right (ordinary R)] using R.line_complete hu

theorem direct_target (hu : u^p^n ≠ u) : Target (p^n) (direct (p^n) d u) := by
  have h := seed_completion R hu
  exact ⟨Closed.of_completion h,by rw [h.2.2.1,ordinary_size R]⟩

theorem curved_target (hu : u^p^n ≠ u) : Target (p^n) (curved (p^n) d u) :=
  (direct_target R hu).turned R (anchor ..) unit_power one_ne_zero 0

theorem exterior (hS : Target (p^n) S) : ∃ u ∈ S, u^p^n ≠ u := by
  by_contra! hn
  have hsub : fixed E (p^n) ⊆ S := by
    intro x hx
    exact (hS.1 _).mpr (fun y hy => R.line (fixed_iff.mp hx) (hn _ hy))
  have h := card_le_card hsub
  have he : (fixed E (p^n)).card = p^n :=
    SquareSupport.subfield_card R.order R.npos (dvd_mul_right ..)
  have hq := R.split
  have hd := R.hd
  have := hS.2
  omega

lemma agree (hS : Target (p^n) S) (hu : u ∈ S) (h : u^p^n ≠ u)
    (hr : d ≤ (core (p^n) S).card+1) :
    core (p^n) S = block (p^n) 2 u := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact block_iff.mpr ⟨h₂,hS.1.edge h₁ hu⟩
  rw [R.block_card h]
  omega

theorem determined (hS : Target (p^n) S) (hu : u ∈ S) (h : u^p^n ≠ u)
    (hr : d ≤ (core (p^n) S).card+1) :
    S = direct (p^n) d u := by
  have he := seed_completion R h
  have hi : insert u (block (p^n) 2 u) ⊆ S := by
    rw [← agree R hS hu h hr]
    exact insert_subset hu (filter_subset _ _)
  refine eq_of_subset_of_card_le ?_ ?_
  · exact fun z hz => (he.2.2.2.2 z).mpr (fun _ hx => hS.1.edge hz (hi hx))
  have := (direct_target R h).2
  have := hS.2
  omega

end PaleyEdge

end

/-! Track which point of a normalized projective clique was originally
at infinity. Inverting about that point needs no transitivity theorem. -/

noncomputable section
namespace PaleyEdge

open OrbitCompletion Finset
open scoped Classical

variable {E : Type*} [Field E] {p n q d : ℕ}
  {x y u v b c : E} {S T : Finset E}

open PaleyChart SquareFields

/-- Either the deleted point is unchanged or it has become one
distinguished vertex of the new finite part. -/
def Charts (S T : Finset E) : Prop :=
  Copy S T ∨ ∃ b ∈ T, Copy S (T.image (turn b 0 1))

lemma shift_turn (h : Power 2 c) (hc : c ≠ 0) (u b : E) (S : Finset E) :
    Copy (S.image (turn u b c)) (S.image (turn u 0 1)) := by
  refine ⟨b,c,hc,h,?_⟩
  rw [image_image]
  apply image_congr
  intro x _
  simp [turn,sim,div_eq_mul_inv]

lemma sim_pivot (hs : Power 2 c) (hc : c ≠ 0) (b u : E) (S : Finset E) :
    Copy (S.image (turn u 0 1)) ((S.image (sim b c)).image (turn (sim b c u) 0 1)) := by
  refine ⟨0,c,hc,hs,?_⟩
  rw [image_image,image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,turn,sim_diff,zero_add]
  rw [sim,zero_add]
  rcases eq_or_ne x u with rfl | h
  · simp
  have := sub_ne_zero.mpr h
  field_simp

lemma Copy.pivot (h : Copy T S) (u : E) :
    ∃ v, (u ∈ S → v ∈ T) ∧ Copy (S.image (turn u 0 1)) (T.image (turn v 0 1)) := by
  obtain ⟨b,c,hc,hs,rfl⟩ := h
  exact ⟨sim b c u,mem_image_of_mem _,sim_pivot hs hc b u S⟩

lemma Charts.normalize {V : Finset E} (h : Charts S T) (he : Copy V T) : Charts S V := by
  rcases h with ha|⟨u,hu,hb⟩
  · exact Or.inl (ha.trans he.symm)
  obtain ⟨v,hv,hc⟩ := he.pivot u
  exact Or.inr ⟨v,hv hu,hb.trans hc⟩

lemma turned_chart (h : Power 2 c) (hc : c ≠ 0) (hu : u ∈ S) (b : E) :
    Charts S (S.image (turn u b c)) := by
  have hi : b ∈ S.image (turn u b c) := by
    simpa [turn] using mem_image_of_mem (turn u b c) hu
  refine Or.inr ⟨b,hi,?_⟩
  have he := shift_turn h hc b u (S.image (turn u b c))
  rw [image_image,show turn b u c ∘ turn u b c = id from
    funext (turn_twice hc u b),image_id] at he
  exact he

lemma normalized_copy (hS : Closed S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    Copy (S.image (rescale u v)) S := by
  refine ⟨-u/(v-u),1/(v-u),div_ne_zero one_ne_zero (sub_ne_zero.mpr huv.symm),
    unit_power.div (hS.edge hv hu),?_⟩
  apply image_congr
  intro x _
  simp only [rescale,sim,div_eq_mul_inv]
  ring

def recenter (S : Finset E) (δ a : E) :=
  ((chartSet δ S).erase a).image (invAt a)

variable {a δ : E}

lemma recenter_size (hδ : δ ∉ S) (ha : a ∈ chartSet δ S) :
    (recenter S δ a).card = S.card := by
  rw [recenter,card_image_of_injective _ (inv_injective _),
    card_erase_of_mem ha,chartSet_card hδ,Nat.add_sub_cancel]

lemma recenter_zero (hδ : δ ∉ S) : Copy (recenter S δ 0) S := by
  refine ⟨-δ,1,one_ne_zero,unit_power,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have he : chartCoord δ z ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hδ))
    refine mem_image.mpr ⟨chartCoord δ z,mem_erase.mpr ⟨he,
      mem_insert_of_mem (mem_image_of_mem _ hz)⟩,?_⟩
    simp [sim,invAt,chartCoord,sub_eq_add_neg,add_comm]
  rw [recenter_size hδ (mem_insert_self ..),card_image_of_injective _ (sim_inj one_ne_zero _)]

lemma recenter_at (hδ : δ ∉ S) (hu : u ∈ S) :
    recenter S δ (chartCoord δ u) = S.image (turn u (δ-u) (-(u-δ)^2)) := by
  have huδ := ne_of_mem_of_not_mem hu hδ
  have h₀ := sub_ne_zero.mpr huδ
  have hc : -(u-δ)^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 h₀)
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rcases eq_or_ne z u with rfl|h
    · refine mem_image.mpr ⟨0,mem_erase.mpr ⟨(inv_ne_zero h₀).symm,mem_insert_self ..⟩,?_⟩
      simp [invAt,chartCoord,turn]
    have hzδ := ne_of_mem_of_not_mem hz hδ
    refine mem_image.mpr ⟨chartCoord δ z,mem_erase.mpr
      ⟨(chartCoord_injective δ).ne h,mem_insert_of_mem (mem_image_of_mem _ hz)⟩,?_⟩
    change (invAt δ z - invAt δ u)⁻¹ = _
    rw [inv_diff _ hzδ huδ,inv_div,turn]
    rw [← neg_sub u z,div_neg,neg_div]
    have h₁ := sub_ne_zero.mpr h.symm
    field_simp
    ring
  rw [recenter_size hδ (mem_insert_of_mem (mem_image_of_mem _ hu)),
    card_image_of_injective _ (turn_inj hc _ _)]

variable [Fintype E] [Fact p.Prime] [CharP E p] (R : Data E p n 2 d)

include R in
theorem recentered (hδ : δ ∉ S) (ha : a ∈ chartSet δ S) (hS : Target q S) :
    Target q (recenter S δ a) ∧ Charts S (recenter S δ a) := by
  rcases mem_insert.mp ha with rfl|ha
  · exact ⟨(recenter_zero hδ).target hS,Or.inl (recenter_zero hδ).symm⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  have hc := neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_mem_of_not_mem hu hδ)))
  have hs := R.flip _ (show Power 2 ((u-δ)^2) from ⟨_,rfl⟩)
  rw [recenter_at hδ hu]
  exact ⟨hS.turned R hu hs hc _,turned_chart hs hc hu _⟩

include R in
theorem marked_subline (hδ : δ ∉ S) (hS : Target (p^n) S)
    (hr : Rich (chartSet δ S) (p^n) d) :
    ∃ T, Target (p^n) T ∧ Charts S T ∧ d ≤ (core (p^n) T).card+1 := by
  obtain ⟨a,ha,u,hu,v,hv,hu',hv',huv,h⟩ := hr
  obtain ⟨hJ,ha'⟩ := recentered R hδ ha hS
  have hT := normalized_copy hJ.1
    (mem_image_of_mem (invAt a) (mem_erase.mpr ⟨hu',hu⟩))
    (mem_image_of_mem (invAt a) (mem_erase.mpr ⟨hv',hv⟩)) ((inv_injective a).ne huv)
  refine ⟨_,hT.target hJ,ha'.normalize hT,?_⟩
  unfold recenter
  rw [image_image]
  exact h

end PaleyEdge

end

/-! For each prescribed exterior point the same two representatives suffice. -/

noncomputable section
namespace PaleyEdge

open OrbitCompletion Finset
open scoped Classical

variable {E : Type*} [Field E] [Fintype E] {p n q d : ℕ}
  {x y u v b c : E} {S T : Finset E}


omit [Fintype E] in
lemma core_move {f : E → E} (hf : Function.Injective f)
    (he : ∀ x : E, x^q = x → (f x)^q = f x) (S : Finset E) :
    (core q S).card ≤ (core q (S.image f)).card := by
  rw [← card_image_of_injective _ hf]
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,he _ (mem_filter.mp hx).2⟩

variable [Fact p.Prime] [CharP E p] (R : Data E p n 2 d)
include R

lemma model_change (hu : u^p^n ≠ u) (hv : v^p^n ≠ v) :
    ∃ b c : E, c ≠ 0 ∧ Power 2 c ∧ sim b c u = v ∧
      ∀ x, x^p^n = x → (sim b c x)^p^n = sim b c x := by
  let c := (v-v^p^n)/(u-u^p^n)
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hv.symm) (sub_ne_zero.mpr hu.symm)
  have hf : c^p^n = c := by
    unfold c
    rw [div_pow,R.trace,R.trace,neg_div_neg_eq]
  have hb : (v-c*u)^p^n = v-c*u := by
    rw [sub_pow_char_pow,mul_pow,hf]
    have he : c*(u-u^p^n) = v-v^p^n := div_mul_cancel₀ _ (sub_ne_zero.mpr hu.symm)
    linear_combination he
  refine ⟨v-c*u,c,hc,(R.power c).mpr (by rw [hf]),by simp [sim],?_⟩
  intro x hx
  rw [sim,add_pow_char_pow,mul_pow,hf,hb,hx]

lemma alternatives (hu : u^p^n ≠ u) (hv : v^p^n ≠ v) :
    Copy (direct (p^n) d v) (direct (p^n) d u) ∧
    Copy (curved (p^n) d v) (curved (p^n) d u) := by
  obtain ⟨b,c,hc,hs,he,hf⟩ := model_change R hu hv
  let U := direct (p^n) d u
  have hu' : u ∈ U := anchor ..
  have hi : Copy (U.image (sim b c)) U := ⟨b,c,hc,hs,rfl⟩
  have hv' : v ∈ U.image (sim b c) := mem_image.mpr ⟨u,hu',he⟩
  have hb : block (p^n) 2 u ⊆ core (p^n) U :=
    fun x hx => mem_filter.mpr ⟨(seed_completion R hu).2.1 (mem_insert_of_mem hx),
      (block_iff.mp hx).1⟩
  have hj := (card_le_card hb).trans (core_move (sim_inj hc b) hf U)
  rw [R.block_card hu] at hj
  have h := determined R (hi.target (direct_target R hu)) hv' hv (by omega)
  refine ⟨by rwa [← h],?_⟩
  unfold curved
  rw [← h,← he]
  exact (sim_pivot hs hc b u U).symm

theorem from_rich_line (hu : u^p^n ≠ u) (hS : Target (p^n) S)
    (hr : d ≤ (core (p^n) S).card+1) : Copy S (direct (p^n) d u) := by
  obtain ⟨v,hv,h⟩ := exterior R hS
  rw [determined R hS hv h hr]
  exact (alternatives R hu h).1

theorem from_chart (hu : u^p^n ≠ u) (hT : Target (p^n) T) (he : Charts S T)
    (hr : d ≤ (core (p^n) T).card+1) :
    Copy S (direct (p^n) d u) ∨ Copy S (curved (p^n) d u) := by
  rcases he with h|⟨v,hv,h⟩
  · exact Or.inl (h.trans (from_rich_line R hu hT hr))
  by_cases hv' : v^p^n = v
  · have hm := core_move (q := p^n) (turn_inj one_ne_zero v 0)
      (fun x hx => by rw [turn,zero_add,div_pow,one_pow,sub_pow_char_pow,hx,hv']) T
    exact Or.inl (h.trans (from_rich_line R hu
      (hT.turned R hv unit_power one_ne_zero 0) (by omega)))
  rw [determined R hT hv hv' hr] at h
  exact Or.inr (h.trans (alternatives R hu hv').2)

end PaleyEdge

end

/-! No affine line contained in the graph meets the curved model
in more than three vertices. This separates the two models even
for the full graph automorphism group. -/

noncomputable section
namespace PaleyEdge

open OrbitCompletion Finset
open scoped Classical

variable {E : Type*} [Field E] {p n q d : ℕ}
  {x y u v b c : E} {S T : Finset E}


open PaleyChart SquareSupport

variable {k z : E}

def Circle (q : ℕ) (k x : E) := x^q*(1+k*x) = x

lemma Circle.regular (h : Circle q k x) : 1+k*x ≠ 0 := by
  intro he
  have hx : x = 0 := by simpa [he] using h.symm
  simp [hx] at he

lemma Circle.diff (h : Circle q k x) (h' : Circle q k y) :
    (x^q-y^q)*(1+k*x)*(1+k*y) = x-y := by
  unfold Circle at *
  linear_combination (1+k*y)*h - (1+k*x)*h'

lemma Circle.no_three (hk : k ≠ 0)
    (hx : Circle q k x) (hy : Circle q k y) (hz : Circle q k z)
    (hxy : y ≠ x) (hxz : z ≠ x)
    (h : (z^q-x^q)*(y-x) = (y^q-x^q)*(z-x)) : z = y := by
  have he : y^q-x^q ≠ 0 := by
    intro he
    have h' := hy.diff hx
    rw [he,zero_mul,zero_mul] at h'
    exact hxy (sub_eq_zero.mp h'.symm)
  have he' : z^q-x^q ≠ 0 := by
    intro he'
    have h' := hz.diff hx
    rw [he',zero_mul,zero_mul] at h'
    exact hxz (sub_eq_zero.mp h'.symm)
  rw [← hy.diff hx,← hz.diff hx] at h
  have hf : (z^q-x^q)*(y^q-x^q)*(1+k*x)*(1+k*y) =
      (z^q-x^q)*(y^q-x^q)*(1+k*x)*(1+k*z) := by
    linear_combination h
  have ht := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero he' he) hx.regular) hf
  exact (mul_left_cancel₀ hk (add_left_cancel ht)).symm

variable [Fintype E] [Fact p.Prime] [CharP E p] (R : Data E p n 2 d)
include R

lemma grid_line (hc : Paired S (p^n) d) (hS : S.card = p^n)
    (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S) : Line S (p^n) := by
  have hd := R.hd
  have he := R.split
  obtain ⟨a,ha,heq⟩ := short_power R.order h₀
    (short_of_size h₀ h₁ (by omega) (by omega) (by omega) hc)
  by_cases hz : a = 0
  · simpa only [Line,hz,pow_zero,pow_one] using heq
  have hp := (Fact.out : p.Prime).one_lt
  have hlt : a < n := by
    by_contra! hn
    have := (Nat.pow_le_pow_right (by omega : 0 < p) hn).trans ha
    omega
  have hsm : p^(n-a) < S.card := by
    rw [hS]
    exact pow_lt_pow_right₀ hp (by omega)
  have hid := equal_exponents hsm (by omega : 1 < S.card)
    (fun z hz => by rw [pow_one]; exact (PureFibers.exponent_diff p hlt.le (heq z hz)).symm)
  exact False.elim ((one_lt_pow₀ hp (by omega : n-a ≠ 0)).ne' hid)

lemma line_slope (hc : ∀ x ∈ S, ∀ y ∈ S, Power 2 (x-y)) (hS : S.card = p^n)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hne : y ≠ x) :
    (z^p^n-x^p^n)*(y-x) = (y^p^n-x^p^n)*(z-x) := by
  have h₀ := sub_ne_zero.mpr hne
  have h₁ := (iterateFrobenius E p n).injective.ne hne
  have hI : y^p^n ≠ x^p^n := by simpa only [iterateFrobenius_def] using h₁
  have hd := sub_ne_zero.mpr hI
  have hpow : Paired (S.image (rescale x y)) (p^n) d := by
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have ht := (R.power _).mp ((hc a ha b hb).div (hc y hy x hx))
    simp only [id_eq]
    rw [← sub_pow_char_pow,rescale_diff]
    exact ht
  have hl := grid_line R hpow
    (by rw [card_image_of_injective _ (rescale_injective hne.symm),hS])
    (by simpa [rescale] using mem_image_of_mem (rescale x y) hx)
    (by simpa [rescale,h₀] using mem_image_of_mem (rescale x y) hy)
    _ (mem_image_of_mem _ hz)
  rw [rescale,div_pow,sub_pow_char_pow,sub_pow_char_pow,div_eq_div_iff hd h₀] at hl
  rwa [mul_comm (y^p^n-x^p^n)]

omit R in
lemma circled (hu : u^p^n ≠ u) (hx : x ∈ curved (p^n) d u) :
    x = turn u 0 1 (u^p^n) ∨ Circle (p^n) (u-u^p^n) x := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  unfold direct at hz
  rw [Data.ordinary_mem] at hz
  rcases hz with ⟨rfl,_⟩|rfl|hz
  · exact Or.inl rfl
  · exact Or.inr (by simp [turn,Circle,(Fact.out : p.Prime).ne_zero])
  right
  have he := (block_iff.mp hz).1
  have ht : z ≠ u := by rintro rfl; contradiction
  have h₀ := sub_ne_zero.mpr ht
  have h₁ : z-u^p^n ≠ 0 := by
    rw [← he,← sub_pow_char_pow]
    exact pow_ne_zero _ h₀
  rw [Circle,turn,zero_add,div_pow,one_pow,sub_pow_char_pow,he]
  field_simp
  ring

theorem three (hu : u^p^n ≠ u) (hc : ∀ x ∈ S, ∀ y ∈ S, Power 2 (x-y))
    (hS : S.card = p^n) : (S ∩ curved (p^n) d u).card ≤ 3 := by
  let B := S ∩ curved (p^n) d u
  let U := B.erase (turn u 0 1 (u^p^n))
  have hU : B.card ≤ U.card+1 := by
    unfold U
    rw [card_erase_eq_ite]
    split <;> omega
  have h (x : E) (hx : x ∈ U) : x ∈ S ∧ Circle (p^n) (u-u^p^n) x := by
    obtain ⟨hx,hb⟩ := mem_erase.mp hx
    obtain ⟨hs,hc⟩ := mem_inter.mp hb
    exact ⟨hs,(circled hu hc).resolve_left hx⟩
  change B.card ≤ 3
  by_contra! hc'
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp
    (show 1 < (U.erase x).card by rw [card_erase_of_mem hx];omega)
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  exact hyz.symm (Circle.no_three (sub_ne_zero.mpr hu.symm) (h _ hx).2 (h _ hy).2
    (h _ hz).2 hyx hzx (line_slope R hc hS (h _ hx).1 (h _ hy).1 (h _ hz).1 hyx))

def Preserves (f : E → E) : Prop :=
  ∀ x y, Power 2 (x-y) → Power 2 (f x-f y)

theorem different (hu : u^p^n ≠ u) (hd : 5 ≤ d)
    {f : E → E} (hf : Function.Injective f) (hg : Preserves f) :
    (direct (p^n) d u).image f ≠ curved (p^n) d u := by
  intro he
  let L := (fixed E (p^n)).image f
  have hc (x : E) (hx : x ∈ L) (y : E) (hy : y ∈ L) : Power 2 (x-y) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact hg a b (R.line (fixed_iff.mp ha) (fixed_iff.mp hb))
  have hl : L.card = p^n := by
    unfold L
    rw [card_image_of_injective _ hf]
    exact subfield_card R.order R.npos (dvd_mul_right ..)
  have hi : (block (p^n) 2 u).image f ⊆ L ∩ curved (p^n) d u := by
    rw [← he]
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_inter.mpr ⟨mem_image_of_mem _ (fixed_iff.mpr (block_iff.mp hz).1),
      mem_image_of_mem _ ((seed_completion R hu).2.1 (mem_insert_of_mem hz))⟩
  have h := (card_le_card hi).trans (three R hu hc hl)
  rw [card_image_of_injective _ hf,R.block_card hu] at h
  omega

end PaleyEdge

end
