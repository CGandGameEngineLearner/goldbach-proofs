import Mathlib
import Conjectures.EdgePublic.TothFullMarkedConditionalBlThreshold

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel Mark783 MeasureTheory Filter Topology
open Equiv (Perm)
open scoped Classical
noncomputable section
namespace Near492
open TothCapstone

def Pois {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (β : ℝ) (μ : Measure Ω)
    (bells : LatEdge d → Ω → Finset ℝ) : Prop :=
  ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
    (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
    (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
    (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
      ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))

def sh {d n : ℕ} (c : ∀ l, Fin n → X d l) (l : ℕ) (v : Fin n) (x : Lat d) : X d l :=
  fun j => c l v j + (x j : ZMod (l+3))

def se {d n : ℕ} (c : ∀ l, Fin n → X d l) (l : ℕ) (v : Fin n) (u : LatEdge d) : E d l :=
  (sh c l v u.1, u.2)

abbrev copies (n : ℕ) (Ω : Type) := Option (Fin n) → Ω

def many {Ω : Type} [MeasurableSpace Ω] (n : ℕ) (μ : Measure Ω) : Measure (copies n Ω) :=
  Measure.pi (fun _ => μ : Option (Fin n) → Measure Ω)

def target {d n r : ℕ} (g : Fin r → Fin n) (z : Fin r → Lat d) (v : Fin n) :=
  (Finset.univ.image z).filter (fun x => ∃ i, g i = v ∧ z i = x)

def hit {d : ℕ} (φ : Perm (Lat d)) (T : Finset (Lat d)) (x y : Lat d) (k : ℕ) : Prop :=
  0 < k ∧ (φ : Lat d → Lat d)^[k] x = y ∧
    ∀ j : ℕ, 0 < j → j < k → (φ : Lat d → Lat d)^[j] x ∉ T

def short {d n r : ℕ} (g : Fin r → Fin n) (z : Fin r → Lat d)
    (pat : Fin r → Fin r → ℕ) (K : ℕ) (v : Fin n) (φ : Perm (Lat d)) : Prop :=
  ∀ i j, g i = v → g j = v → ∀ k : ℕ, 0 < k → k ≤ K →
    (hit φ (target g z v) (z i) (z j) k ↔ pat i j = k)


lemma labShift {d n : ℕ} (c : ∀ l, Fin n → X d l)
    (hc : ∀ v w, v ≠ w → ∀ x, ∀ᶠ l in atTop, sh c l v x ≠ c l w)
    (v w : Fin n) (x y : Lat d) :
    ∀ᶠ l in atTop, sh c l v x = sh c l w y → v = w ∧ x = y := by
  by_cases h : v = w
  · subst w
    have hf : ∀ᶠ l in (atTop : Filter ℕ), ∀ i, (y i - x i).natAbs < l+3 := by
      apply eventually_all.mpr
      intro i
      filter_upwards [eventually_ge_atTop (y i - x i).natAbs] with l hl
      omega
    filter_upwards [hf] with l hl hxy
    refine ⟨rfl, funext fun i => ?_⟩
    have he : (x i : ZMod (l+3)) = (y i : ZMod (l+3)) :=
      (add_left_cancel (congrFun hxy i : c l v i + (x i : ZMod (l+3)) = c l v i + (y i : ZMod (l+3))))
    have hv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he)
    by_contra hn
    have hpos : 0 < (y i - x i).natAbs := by omega
    exact (hl i).not_ge (by have hle := Nat.le_of_dvd hpos hv; omega)
  filter_upwards [hc v w h (x-y)] with l hl he
  apply (hl _).elim
  funext i
  have hh : c l v i + (x i : ZMod (l+3)) = c l w i + (y i : ZMod (l+3)) := congrFun he i
  simp only [sh, Pi.sub_apply, Int.cast_sub, ← add_sub_assoc, hh, add_sub_cancel_right]

lemma labSep {d n : ℕ} (c : ∀ l, Fin n → X d l)
    (hc : ∀ v w, v ≠ w → ∀ x, ∀ᶠ l in atTop, sh c l v x ≠ c l w)
    (x y : Fin n × LatEdge d) :
    ∀ᶠ l in atTop, embEdge (L := l+3) (se c l x.1 x.2) =
      embEdge (L := l+3) (se c l y.1 y.2) → x = y := by
  filter_upwards [labShift c hc x.1 y.1 x.2.1 y.2.1] with l hl he
  have h := embEdge_injective he
  have hx := hl (congrArg Prod.fst h)
  have hdir := congrArg Prod.snd h
  exact Prod.ext hx.1 (Prod.ext hx.2 hdir)

lemma labAssign {d n : ℕ} (c : ∀ l, Fin n → X d l)
    (hc : ∀ v w, v ≠ w → ∀ x, ∀ᶠ l in atTop, sh c l v x ≠ c l w) :
    ∃ q : ℕ → LatEdge d → Option (Fin n) × LatEdge d,
      (∀ l, Function.Injective (q l)) ∧
      ∀ v e, ∀ᶠ l in atTop, q l (embEdge (L := l+3) (se c l v e)) = (some v,e) := by
  let F (l : ℕ) (x : Fin n × LatEdge d) := embEdge (L := l+3) (se c l x.1 x.2)
  let R (l : ℕ) (y : Option (Fin n) × LatEdge d) :=
    y.1.elim y.2 (fun v => F l (v,y.2))
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (Fin n × LatEdge d)
  have aux (l : ℕ) (u : LatEdge d) :
      ∃ z, R l z = u ∧ ∀ x, F l x = u →
        ∃ y : Fin n × LatEdge d, z = (some y.1,y.2) ∧ code y ≤ code x := by
    by_cases h : ∃ x, F l x = u
    · have ha : ∃ m : ℕ, ∃ x, F l x = u ∧ code x = m := by
        obtain ⟨x,hx⟩ := h
        exact ⟨_,x,hx,rfl⟩
      obtain ⟨y,hy,hmin⟩ := Nat.find_spec ha
      refine ⟨(some y.1,y.2), hy, fun x hx => ⟨y,rfl,?_⟩⟩
      rw [hmin]
      exact Nat.find_min' ha ⟨x,hx,rfl⟩
    exact ⟨(none,u),rfl, fun x hx => (h ⟨x,hx⟩).elim⟩
  choose q hq hmin using aux
  refine ⟨q, fun l => Function.LeftInverse.injective (f := q l) (g := R l) (hq l), ?_⟩
  intro v e
  let S := code ⁻¹' Set.Iic (code (v,e))
  have hs : S.Finite := (Set.finite_Iic _).preimage hcode.injOn
  have ok : ∀ᶠ l in atTop, ∀ x ∈ S, F l x = F l (v,e) → x = (v,e) :=
    (eventually_all_finite hs).mpr fun x _ => labSep c hc x (v,e)
  filter_upwards [ok] with l hl
  obtain ⟨y,hq',hy⟩ := hmin l _ (v,e) rfl
  have he : F l y = F l (v,e) := by
    have h := hq l (F l (v,e))
    rw [hq'] at h
    exact h
  have h := hl y hy he
  rw [h] at hq'
  exact hq'

lemma labPoisAny {d : ℕ} {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {β : ℝ} {μ : Measure Ω} {bells : LatEdge d → Ω → Finset ℝ} (hp : Pois β μ bells)
    (edge : I → LatEdge d) (a b : I → ℝ) (k : I → ℕ)
    (hab : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β)
    (hs : ∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) :
    (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
      ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) := by
  let r := (Fintype.equivFin I).symm
  have h := hp _ (edge ∘ r) (a ∘ r) (b ∘ r) (k ∘ r) (fun i => hab _)
    (fun i j hne => hs _ _ (r.injective.ne hne))
  have he : {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i} =
      {ω | ∀ j, clockCount bells ((edge ∘ r) j) ((a ∘ r) j) ((b ∘ r) j) ω = (k ∘ r) j} := by
    ext ω
    refine ⟨fun h j => h (r j), ?_⟩
    intro h i
    obtain ⟨j,rfl⟩ := r.surjective i
    exact h j
  rw [he,h]
  exact r.prod_comp (fun i => Real.exp (-(b i - a i)) * (b i - a i) ^ k i /
    (Nat.factorial (k i) : ℝ))

lemma labPois {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {β : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {bells : LatEdge d → Ω → Finset ℝ}
    (hp : Pois β μ bells) (q : LatEdge d → Option (Fin n) × LatEdge d)
    (hq : Function.Injective q) :
    Pois β (many n μ) (fun e ω => bells (q e).2 (ω (q e).1)) := by
  intro m edge a b k hab hs
  let group (i : Fin m) := (q (edge i)).1
  let u (i : Fin m) := (q (edge i)).2
  let S (z : Option (Fin n)) := {ω | ∀ i : {i // group i = z},
    clockCount bells (u i) (a i) (b i) ω = k i}
  have he : {ω : copies n Ω | ∀ i, clockCount (fun e ω => bells (q e).2 (ω (q e).1))
      (edge i) (a i) (b i) ω = k i} = Set.univ.pi S := by
    ext ω
    constructor
    · rintro h z _ ⟨i,rfl⟩
      exact h i
    intro h i
    exact h (group i) (Set.mem_univ _) ⟨i,rfl⟩
  rw [he, many, Measure.pi_pi, ENNReal.toReal_prod, ← Fintype.prod_fiberwise group]
  refine Finset.prod_congr rfl fun z _ => ?_
  refine labPoisAny hp (fun i : {i // group i = z} => u i) (fun i => a i)
    (fun i => b i) (fun i => k i) (fun i => hab _) ?_
  intro i j hij hsame
  apply hs i j (fun h => hij (Subtype.ext h))
  exact hq (Prod.ext (i.property.trans j.property.symm) hsame)

lemma labelClocks {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {bells : LatEdge d → Ω → Finset ℝ}
    (hr : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hm : ∀ e s t, Measurable (clockCount bells e s t)) (hp : Pois β μ bells)
    (c : ∀ l, Fin n → X d l)
    (hc : ∀ v w, v ≠ w → ∀ x, ∀ᶠ l in atTop, sh c l v x ≠ c l w) :
    ∃ B : ℕ → LatEdge d → copies n Ω → Finset ℝ,
      (∀ l e ω, ∀ u ∈ B l e ω, 0 < u ∧ u ≤ β) ∧
      (∀ l e s t, Measurable (clockCount (B l) e s t)) ∧
      (∀ l, Pois β (many n μ) (B l)) ∧
      (∀ v e, ∀ᶠ l in atTop, ∀ ω, B l (embEdge (L:=l+3) (se c l v e)) ω = bells e (ω (some v))) := by
  obtain ⟨q, hq, hlim⟩ := labAssign c hc
  refine ⟨fun l e ω => bells (q l e).2 (ω (q l e).1), fun l e ω => hr _ _, ?_,
    fun l => labPois hp _ (hq l), ?_⟩
  · intro l e s t
    exact (hm (q l e).2 s t).comp (measurable_pi_apply (q l e).1)
  intro v e
  filter_upwards [hlim v e] with l hl ω
  rw [hl]



def pathRun {α : Type} (S : ℝ → Perm α) (ts : List ℝ) (s : ℝ) (x : α) :=
  ts.foldl (fun y t => if s < t then S t y else y) x

lemma pathRunCons {α : Type} (S : ℝ → Perm α) (ts : List ℝ) (s t : ℝ) (x : α) :
    pathRun S (t :: ts) s x = pathRun S ts s (if s < t then S t x else x) := rfl

lemma pathRunAll {α : Type} (S : ℝ → Perm α) (ts : List ℝ) (s : ℝ) (x : α)
    (τ : Perm α) (h : ∀ u ∈ ts, s < u) :
    pathRun S ts s (τ x) = (ts.foldl (fun σ t => S t * σ) τ) x := by
  induction ts generalizing τ with
  | nil => rfl
  | cons t ts ih =>
    rw [pathRunCons, ite_eq_left (h t (List.mem_cons_self ..)), List.foldl_cons]
    exact ih (S t * τ) (fun u hu => h u (List.mem_cons_of_mem _ hu))

lemma pathRunDone {α : Type} (S : ℝ → Perm α) (ts : List ℝ) (s : ℝ) (x : α)
    (h : ∀ u ∈ ts, s < u → S u x = x) :
    pathRun S ts s x = x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hfix : (if s < t then S t x else x) = x := by
      split
      · exact h _ (List.mem_cons_self ..) ‹s < t›
      · rfl
    rw [pathRunCons, hfix]
    exact ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))

lemma pathRunStep {α : Type} (S : ℝ → Perm α) (ts : List ℝ) {s t : ℝ} {x y : α}
    (hord : ts.Pairwise (· < ·)) (hst : s < t) (ht : t ∈ ts)
    (hquiet : ∀ u ∈ ts, s < u → u < t → S u x = x) (hstep : S t x = y) :
    pathRun S ts s x = pathRun S ts t y := by
  induction ts with
  | nil => simp at ht
  | cons u ts ih =>
    obtain ⟨hlt, hp⟩ := List.pairwise_cons.mp hord
    rw [pathRunCons, pathRunCons]
    rcases List.mem_cons.mp ht with htu | htu
    · subst u
      rw [ite_eq_left hst, hstep, ite_eq_right (lt_irrefl _)]
      exact (pathRunAll S ts s y 1 (fun w hw => hst.trans (hlt w hw))).trans
        (pathRunAll S ts t y 1 hlt).symm
    · have hut : u < t := hlt _ htu
      have hfix : (if s < u then S u x else x) = x := by
        split
        · exact hquiet _ (List.mem_cons_self ..) ‹s < u› hut
        · rfl
      rw [hfix, ite_eq_right (not_lt.mpr hut.le)]
      exact ih hp htu (fun w hw => hquiet w (List.mem_cons_of_mem _ hw))

lemma pathTip {d n : ℕ} (c : ∀ l, Fin n → X d l) (v : Fin n)
    (l : ℕ) (e : LatEdge d) :
    torTip (L := l+3) (se c l v e) = sh c l v (frozenTip e) := by
  funext j
  by_cases hj : j = e.2
  · subst j
    simp [torTip, se, sh, frozenTip, add_assoc]
  · simp [torTip, se, sh, frozenTip, hj]

lemma pathInc {d n : ℕ} (c : ∀ l, Fin n → X d l) (v : Fin n)
    (l : ℕ) (x : Lat d) (e : TorEdge d (l+3))
    (h : sh c l v x = e.1 ∨ sh c l v x = torTip e) :
    ∃ dir : Fin d × Bool, e = se c l v (latStepEdge x dir) := by
  rcases h with he | he
  · exact ⟨(e.2, true), Prod.ext he.symm rfl⟩
  · refine ⟨(e.2, false), ?_⟩
    let f := latStepEdge x (e.2, false)
    have hx : frozenTip f = x := by
      funext i
      by_cases hi : i = e.2
      · subst i; simp [f, latStepEdge, frozenTip]
      · simp [f, latStepEdge, frozenTip, hi]
    have ht : torTip e = torTip (L := l+3) (se c l v f) := by
      rw [pathTip, hx, he]
    have hdir : (se c l v f).2 = e.2 := rfl
    refine Prod.ext ?_ hdir.symm
    funext i
    have hi := congrFun ht i
    by_cases hi' : i = e.2
    · subst i
      simpa only [torTip, hdir, Function.update_self, add_left_inj] using hi
    · simpa only [torTip, hdir, Function.update_of_ne hi'] using hi

lemma pathSwap {d L : ℕ} [NeZero L] {Ξ : Type} {β : ℝ} (hβ : 0 < β)
    {A : LatEdge d → Ξ → Finset ℝ} {ξ : Ξ}
    (hr : ∀ e w, ∀ u ∈ A e w, 0 < u ∧ u ≤ β) (hs : ξ ∉ SimulSet A β)
    {e : TorEdge d L} {u : ℝ} (hu : u ∈ A (embEdge e) ξ) :
    timeSwap A L ξ u = Equiv.swap e.1 (torTip e) := by
  refine timeSwap_eq_of_unique hu (fun a ha => ?_)
  by_contra hne
  exact Finset.disjoint_left.mp
    (disjoint_bells_of_not_mem_SimulSet hβ hr hs (fun h => hne (embEdge_injective h))) ha hu

lemma pathFix {d n l : ℕ} {Ω Ξ : Type} {β : ℝ} (hβ : 0 < β)
    (c : ∀ l, Fin n → X d l) (v : Fin n)
    {A : LatEdge d → Ξ → Finset ℝ} {bells : LatEdge d → Ω → Finset ℝ}
    {ξ : Ξ} {ω : Ω}
    (hr : ∀ e w, ∀ u ∈ A e w, 0 < u ∧ u ≤ β) (hs : ξ ∉ SimulSet A β)
    (x : Lat d)
    (hk : ∀ dir, A (embEdge (L := l+3) (se c l v (latStepEdge x dir))) ξ =
      bells (latStepEdge x dir) ω)
    (u : ℝ) (hu : u ∈ (allTorTimes A (l+3) ξ).sort (· ≤ ·))
    (hquiet : ∀ f, frozenTouches f x → u ∉ bells f ω) :
    timeSwap A (l+3) ξ u (sh c l v x) = sh c l v x := by
  obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp ((Finset.mem_sort (· ≤ ·)).mp hu)
  have hn : ¬ (sh c l v x = e.1 ∨ sh c l v x = torTip e) := by
    intro htouch
    obtain ⟨dir, rfl⟩ := pathInc c v l x e htouch
    have hbell : u ∈ bells (latStepEdge x dir) ω := (hk dir) ▸ he
    apply hquiet _ _ hbell
    rcases latStepEdge_endpoints x dir with hdir | hdir
    · exact Or.inl hdir.1.symm
    · exact Or.inr hdir.1.symm
  rw [pathSwap hβ hr hs he]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hn (.inl h)) (fun h => hn (.inr h))

lemma pathShift {d n : ℕ} {Ω Ξ : Type} {β : ℝ} (hβ : 0 < β)
    (c : ∀ l, Fin n → X d l) (v : Fin n)
    (B : ℕ → LatEdge d → Ξ → Finset ℝ) (bells : LatEdge d → Ω → Finset ℝ)
    (ξ : Ξ) (ω : Ω) (hr : ∀ l e w, ∀ u ∈ B l e w, 0 < u ∧ u ≤ β)
    (hs : ∀ l, ξ ∉ SimulSet (B l) β)
    (hk : ∀ e, ∀ᶠ l in atTop, B l (embEdge (L:=l+3) (se c l v e)) ξ = bells e ω)
    {x y : Lat d} (hx : frozenEndsAt bells ω x y) :
    ∀ᶠ l in atTop, sortedTorusPerm (B l) (l+3) ξ (sh c l v x) = sh c l v y := by
  let S (l : ℕ) := timeSwap (B l) (l+3) ξ
  let ts (l : ℕ) := (allTorTimes (B l) (l+3) ξ).sort (· ≤ ·)
  have hk' (a : Lat d) : ∀ᶠ l in atTop, ∀ dir,
      B l (embEdge (L:=l+3) (se c l v (latStepEdge a dir))) ξ =
        bells (latStepEdge a dir) ω :=
    Filter.eventually_all.mpr (fun dir => hk (latStepEdge a dir))
  have hchain : ∀ {p : ℝ × Lat d}, Relation.ReflTransGen (frozenStep bells ω) (0, x) p →
      ∀ᶠ l in atTop, sortedTorusPerm (B l) (l+3) ξ (sh c l v x) =
        pathRun (S l) (ts l) p.1 (sh c l v p.2) := by
    intro p hp
    induction hp with
    | refl =>
      refine Filter.Eventually.of_forall (fun l => ?_)
      refine (pathRunAll (S l) (ts l) 0 (sh c l v x) 1 ?_).symm
      intro u hu
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp ((Finset.mem_sort (· ≤ ·)).mp hu)
      exact (hr l _ _ u he).1
    | @tail p q _ hstep ih =>
      obtain ⟨hlt, hquiet, e, he, hends⟩ := hstep
      filter_upwards [ih, hk' p.2, hk e] with l hl hkl hke
      have he' : q.1 ∈ B l (embEdge (L:=l+3) (se c l v e)) ξ := by rwa [hke]
      have hmem : q.1 ∈ ts l := (Finset.mem_sort (· ≤ ·)).mpr
        (Finset.mem_biUnion.mpr ⟨se c l v e, Finset.mem_univ _, he'⟩)
      refine hl.trans (pathRunStep (S l) (ts l) (finset_sort_pairwise_lt _) hlt hmem ?_ ?_)
      · intro u hu hlu hul
        exact pathFix hβ c v (hr l) (hs l) p.2 hkl u hu
          (fun f htouch hbell => hquiet f htouch u hbell hlu hul)
      · unfold S
        rw [pathSwap hβ (hr l) (hs l) he', pathTip]
        rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [h₁, h₂]
          exact Equiv.swap_apply_left _ _
        · rw [h₁, h₂]
          exact Equiv.swap_apply_right _ _
  obtain ⟨t, hp, hend⟩ := hx
  filter_upwards [hchain hp, hk' y] with l hl hkl
  refine hl.trans (pathRunDone (S l) (ts l) t (sh c l v y) ?_)
  intro u hu htu
  exact pathFix hβ c v (hr l) (hs l) y hkl u hu
    (fun f htouch hbell => (hend f htouch u hbell).not_gt htu)


lemma short_iff {d n r l : ℕ} (g : Fin r → Fin n) (z : Fin r → Lat d)
    (pat : Fin r → Fin r → ℕ) (K : ℕ) (root : Fin r → X d l) (σ : Perm (X d l))
    (φ : Fin n → Perm (Lat d))
    (hp : ∀ i j, g i ≠ g j → pat i j = 0)
    (he : ∀ i j k, k ≤ K → (d0 σ (root i) k = root j ↔
      g i = g j ∧ ((φ (g i)) : Lat d → Lat d)^[k] (z i) = z j)) :
    J root K σ = pat ↔ (∀ i j, pat i j ≤ K) ∧ ∀ v, short g z pat K v (φ v) := by
  have hJ (i j : Fin r) (k : ℕ) (hk : 0 < k) (hK : k ≤ K) :
      J root K σ i j = k ↔ d0 σ (root i) k = root j ∧
        ∀ u : ℕ, 0 < u → u < k → ∀ b, d0 σ (root i) u ≠ root b := by
    obtain ⟨hn, _, ⟨b,hb⟩, havoid⟩ := gap_spec root σ i
    constructor
    · intro hj
      unfold J at hj
      split at hj
      · rename_i hh
        subst k
        exact ⟨hh.2, havoid⟩
      · omega
    · rintro ⟨hx, hy⟩
      have hgap : gap root σ i = k :=
        le_antisymm (le_of_not_gt fun h => havoid k hk h j hx)
          (le_of_not_gt fun h => hy _ hn h b hb)
      have hend : ends root σ i j := by
        unfold ends
        rw [hgap]
        exact hx
      unfold J
      rw [ite_eq_left (And.intro (hgap.le.trans hK) hend), hgap]
  have hcomp (v : Fin n) (i j : Fin r) (hi : g i = v) (hj : g j = v)
      (k : ℕ) (hk : 0 < k) (hle : k ≤ K) :
      hit (φ v) (target g z v) (z i) (z j) k ↔ J root K σ i j = k := by
    subst v
    rw [hJ i j k hk hle]
    constructor
    · rintro ⟨_, hx, hs⟩
      refine ⟨(he i j k hle).mpr ⟨hj.symm, hx⟩, ?_⟩
      intro u hu hlt b hb
      obtain ⟨hg, hz⟩ := (he i b u (hlt.le.trans hle)).mp hb
      exact hs u hu hlt (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hz.symm⟩, b, hg.symm, hz.symm⟩)
    · rintro ⟨hx, hs⟩
      refine ⟨hk, ((he i j k hle).mp hx).2, ?_⟩
      intro u hu hlt hm
      obtain ⟨b, hg, hz⟩ := (Finset.mem_filter.mp hm).2
      exact hs u hu hlt b ((he i b u (hlt.le.trans hle)).mpr ⟨hg.symm, hz.symm⟩)
  have hJK (i j : Fin r) : J root K σ i j ≤ K := by
    unfold J
    split
    · exact ‹_ ∧ _›.1
    · exact Nat.zero_le _
  constructor
  · intro heq
    subst pat
    exact ⟨hJK, hcomp⟩
  · rintro ⟨hpat, hshort⟩
    funext i j
    by_cases hpij : 0 < pat i j
    · have hg : g i = g j := by
        by_contra hne
        exact hpij.ne' (hp i j hne)
      exact (hcomp (g i) i j rfl hg.symm _ hpij (hpat i j)).mp
        ((hshort (g i) i j rfl hg.symm _ hpij (hpat i j)).mpr rfl)
    by_cases hh : 0 < J root K σ i j
    · have hg := ((he i j _ (hJK i j)).mp ((hJ i j _ hh (hJK i j)).mp rfl).1).1
      exact ((hshort (g i) i j rfl hg.symm _ hh (hJK i j)).mp
        ((hcomp (g i) i j rfl hg.symm _ hh (hJK i j)).mpr rfl)).symm
    · omega



lemma gapSetMeas {d l r : ℕ} {β : ℝ} {W : Type} [MeasurableSpace W]
    {ρ : Measure W} {S : W → Perm (X d l)} (hs : Hide801.Law β ρ S)
    (root : Fin r → X d l) (k : ℕ) (pat : Fin r → Fin r → ℕ) :
    MeasurableSet {w | J root k (S w) = pat} := by
  have h := (hs (fun σ => if J root k σ = pat then 1 else 0)).1
  simpa using measurableSet_eq_fun h (measurable_const (a := (1 : ℝ)))

lemma gapChange {d l r : ℕ} {β : ℝ} {W : Type} [MeasurableSpace W]
    {ρ : Measure W} [IsProbabilityMeasure ρ] {S : W → Perm (X d l)}
    (hs : Hide801.Law β ρ S) (root : Fin r → X d l) (pat : Fin r → Fin r → ℕ)
    {C : Set W} (hm : MeasurableSet C) {s c : ℕ} (hle : s ≤ c) :
    ‖ρ.real {w | J root c (S w) = pat ∧ w ∈ C} -
      ρ.real {w | J root s (S w) = pat ∧ w ∈ C}‖ ≤ avg d l β (med root s c) := by
  let T (k : ℕ) := {w | J root k (S w) = pat ∧ w ∈ C}
  have ht (k) : MeasurableSet (T k) := (gapSetMeas hs root k pat).inter hm
  have hi (k) : Integrable ((T k).indicator (1 : W → ℝ)) ρ :=
    (integrable_const (1:ℝ)).indicator (ht k)
  rw [← integral_indicator_one (ht c), ← integral_indicator_one (ht s),
    ← integral_sub (hi c) (hi s), ← (hs (med root s c)).2]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((hi c).sub (hi s)).norm (Mask847.med_int hs root s c) ?_)
  intro w
  change ‖(T c).indicator (1 : W → ℝ) w - (T s).indicator (1 : W → ℝ) w‖ ≤ med root s c (S w)
  by_cases h : ∃ i, s < gap root (S w) i ∧ gap root (S w) i ≤ c
  · obtain ⟨i,hi,hj⟩ := h
    apply le_trans _ (med_one i hi hj)
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> norm_num
  have hJ : J root c (S w) = J root s (S w) := by
    funext i j
    have he : gap root (S w) i ≤ c ↔ gap root (S w) i ≤ s :=
      ⟨fun hi => le_of_not_gt fun hj => h ⟨i,hj,hi⟩, fun hi => hi.trans hle⟩
    simp only [J, he]
  have he : w ∈ T c ↔ w ∈ T s := by simp only [T, Set.mem_ofPred_eq, hJ]
  simpa only [Set.indicator_apply, he, sub_self, norm_zero] using med_nn root s c (S w)

lemma gapSqueeze {d r : ℕ} {β : ℝ} (hh : HitSmall d β)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (root : ∀ l, Fin r → X d l) (pat : Fin r → Fin r → ℕ) (S : ∀ l, W → Perm (X d l))
    (hs : ∀ l, Hide801.Law β ρ (S l)) (C : ℕ → Set W) (hm : ∀ l, MeasurableSet (C l))
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (hcv : Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0))
    (A : ℕ → ℝ) (a : ℝ) (ha : Tendsto A atTop (𝓝 a))
    (hlim : ∀ k, Tendsto (fun l => ρ.real {w | J (root l) k (S l w) = pat ∧ w ∈ C l})
      atTop (𝓝 (A k))) :
    Tendsto (fun l => ρ.real {w | J (root l) (cut l) (S l w) = pat ∧ w ∈ C l})
      atTop (𝓝 a) := by
  let p (k l : ℕ) := ρ.real {w | J (root l) k (S l w) = pat ∧ w ∈ C l}
  have hp (k) : Tendsto (fun l => p k l - A k) atTop (𝓝 0) := by
    simpa only [sub_self] using (hlim k).sub (tendsto_const_nhds (x := A k))
  obtain ⟨s,hle,ht,hdiag⟩ := Mask847.select_slow hc (fun k l => p k l - A k) hp
  have hclose : Tendsto (fun l => p (cut l) l - p (s l) l) atTop (𝓝 0) :=
    squeeze_zero_norm (fun l => gapChange (hs l) (root l) pat (hm l) (hle l))
      (med_zero hh root ht hle hcv)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    hclose.add (hdiag.add (ha.comp ht))



def gridRead (β : ℝ) (K : ℕ) (a b : ℝ) (c : Fin K → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K => (i.val:ℝ)*β/K ∈ Set.Ico a b), c i

lemma gridCompare (β x a : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ i : Fin K, x ∈ Usha409.slot β K i → (a ≤ (i.val:ℝ)*β/K ↔ a < x) := by
  by_cases ha : a < x
  · have hlim : Tendsto (fun K : ℕ => β / (K:ℝ)) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop β
    filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr ha))] with K hK i hi
    have hwidth : (((i.val+1:ℕ):ℝ)*β/K) - (i.val:ℝ)*β/K = β / (K:ℝ) := by
      push_cast
      ring
    exact ⟨fun _ => ha, fun _ => by linarith only [hwidth, hK, hi.2]⟩
  · exact Eventually.of_forall fun _ _ hi =>
      ⟨fun h => lt_of_le_of_lt h hi.1, fun h => (ha h).elim⟩

lemma gridRead_eventual {β : ℝ} (hβ : 0 < β) (s : Finset ℝ)
    (hr : ∀ x ∈ s, 0 < x ∧ x ≤ β) (a b : ℝ) :
    ∀ᶠ K : ℕ in atTop, gridRead β K a b
      (fun i => (s.filter fun x => x ∈ Usha409.slot β K i).card) =
      (s.filter fun x => x ∈ Set.Ioc a b).card := by
  have cmp (c : ℝ) : ∀ᶠ K : ℕ in atTop, ∀ x ∈ s, ∀ i : Fin K,
      x ∈ Usha409.slot β K i → (c ≤ (i.val:ℝ)*β/K ↔ c < x) :=
    (eventually_all_finite s.finite_toSet).mpr fun x _ => gridCompare β x c
  filter_upwards [cmp a, cmp b, eventually_gt_atTop 0] with K ha hb hK
  unfold gridRead
  simp only [Finset.card_eq_sum_ones]
  simp_rw [Finset.sum_filter (fun x => x ∈ Usha409.slot β K _), Finset.sum_filter (fun x => x ∈ Set.Ioc a b)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i, hi⟩ := exists_subinterval_of_mem_Ioc hβ (hr x hx).1 (hr x hx).2 hK
  have hi' : x ∈ Usha409.slot β K i := hi
  have hj (j : Fin K) (hne : j ≠ i) : x ∉ Usha409.slot β K j := fun he =>
    (Usha409.slot_order hβ j i hne).elim (fun h => hi.1.not_ge (he.2.trans h))
      (fun h => he.1.not_ge (hi.2.trans h))
  have hiff : (i.val:ℝ)*β/K ∈ Set.Ico a b ↔ x ∈ Set.Ioc a b := by
    rw [Set.mem_Ico, Set.mem_Ioc, ha x hx i hi', ← not_lt (a := b) (b := x), ← hb x hx i hi', not_le]
  rw [Finset.sum_filter, Finset.sum_eq_single i]
  · simp only [hiff, hi', ite_true]
  · intro j _ hne
    simp [hj j hne]
  · simp

lemma gridRead_cells {d l : ℕ} {β : ℝ} (hβ : 0 < β) {Ω : Type}
    {B : LatEdge d → Ω → Finset ℝ} (hr : ∀ e ω, ∀ u ∈ B e ω, 0 < u ∧ u ≤ β)
    (ω : Ω) (u : E d l) (a b : ℝ) :
    ∀ᶠ K : ℕ in atTop, gridRead β K a b (Usha409.cells β K B ω u) =
      clockCount B (embEdge (L:=l+3) u) a b ω := by
  filter_upwards [gridRead_eventual hβ (B (embEdge (L:=l+3) u) ω) (hr _ ω) a b] with K hK
  have eq (a b : ℝ) : clockCount B (embEdge (L:=l+3) u) a b ω =
      ((B (embEdge (L:=l+3) u) ω).filter fun x => x ∈ Set.Ioc a b).card := by
    unfold clockCount
    congr!
  have hgrid : Usha409.cells β K B ω u =
      fun i => ((B (embEdge (L:=l+3) u) ω).filter fun x => x ∈ Usha409.slot β K i).card :=
    by
      funext i
      unfold Usha409.cells Usha409.slot clockCount
      congr!
  rwa [hgrid, eq]

lemma gridRead_num {d l : ℕ} {β : ℝ} (hβ : 0 < β) {W : Type}
    (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ)
    (ht : Hide801.Sorted β N t) (w : W) (u : E d l) (a b : ℝ) :
    ∀ᶠ K : ℕ in atTop, gridRead β K a b
      (fun i => Hide801.num N e t w u (Usha409.slot β K i)) =
      Hide801.num N e t w u (Set.Ioc a b) := by
  let B := Usha409.records (N w) (e w) (t w)
  have hr : ∀ v ω, ∀ x ∈ B v ω, 0 < x ∧ x ≤ β := by
    intro v ω x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have h := ht w j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    exact ⟨h.1,h.2.1⟩
  have eq (a b : ℝ) : clockCount B (embEdge (L:=l+3) u) a b () =
      Hide801.num N e t w u (Set.Ioc a b) := by
    unfold B Hide801.num
    rw [Usha409.rec_count (t := t w) (N := N w) (e := e w)
      (fun k hk => (ht w k hk).2.2) u a b]
    congr!
  have hgrid (K : ℕ) : Usha409.cells β K B () u =
      fun i => Hide801.num N e t w u (Usha409.slot β K i) := funext fun _ => eq _ _
  filter_upwards [gridRead_cells hβ hr () u a b] with K hK
  rwa [hgrid, eq] at hK

lemma gridSep (β : ℝ) (s : Finset ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ x ∈ s, ∀ y ∈ s, ∀ i : Fin K,
      x ∈ Usha409.slot β K i → y ∈ Usha409.slot β K i → x = y := by
  have cmp : ∀ᶠ K : ℕ in atTop, ∀ x ∈ s, ∀ y ∈ s, ∀ i : Fin K,
      y ∈ Usha409.slot β K i → (x ≤ (i.val:ℝ)*β/K ↔ x < y) :=
    (eventually_all_finite s.finite_toSet).mpr fun x _ =>
      (eventually_all_finite s.finite_toSet).mpr fun y _ => gridCompare β y x
  filter_upwards [cmp] with K h x hx y hy i hi hj
  exact le_antisymm (le_of_not_gt fun he => hj.1.not_ge ((h y hy x hx i hi).mpr he))
    (le_of_not_gt fun he => hi.1.not_ge ((h x hx y hy i hj).mpr he))

lemma gridDecode {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {B : LatEdge d → Ω → Finset ℝ}
    (hr : ∀ e ω, ∀ u ∈ B e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hω : ω ∉ SimulSet B β) :
    ∀ᶠ K : ℕ in atTop, Usha409.decode hd K (Usha409.cells (l:=l) β K B ω) =
      sortedTorusPerm B (l+3) ω := by
  filter_upwards [gridSep β (allTorTimes B (l+3) ω), eventually_gt_atTop 0] with K hs hK
  have mem {u : TorEdge d (l+3)} {x : ℝ} (hx : x ∈ B (embEdge u) ω) :
      x ∈ allTorTimes B (l+3) ω := Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hx⟩
  apply torusPerm_discEdgeBits_eq_sorted hβ hr hd hK
  intro hbad
  rcases Set.mem_iUnion.mp hbad with ⟨i, h1 | h2⟩
  · obtain ⟨u,hu⟩ := Set.mem_iUnion.mp h1
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) hu)
    obtain ⟨hx',hx''⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := Finset.mem_filter.mp hy
    exact hne (hs x (mem hx') y (mem hy') i hx'' hy'')
  · obtain ⟨⟨⟨u,v⟩,hne⟩,hu,hv⟩ := Set.mem_iUnion.mp h2
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hu)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hv)
    obtain ⟨hx',hx''⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := Finset.mem_filter.mp hy
    have heq := hs x (mem hx') y (mem hy') i hx'' hy''
    have hdj : Disjoint (B (embEdge u) ω) (B (embEdge v) ω) :=
      disjoint_bells_of_not_mem_SimulSet hβ hr hω (fun e => hne (embEdge_injective e))
    exact Finset.disjoint_left.mp hdj hx' (heq ▸ hy')

lemma gridMeasure {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : ℕ → Set Ω) (T : Set Ω) (hm : ∀ K, MeasurableSet (A K))
    (h : ∀ᵐ ω ∂μ, ∀ᶠ K in atTop, ω ∈ A K ↔ ω ∈ T) :
    Tendsto (fun K => μ (A K)) atTop (𝓝 (μ T)) := by
  let L := ⋃ n : ℕ, ⋂ K : ℕ, ⋂ (_ : n ≤ K), A K
  have hL : MeasurableSet L := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun K => MeasurableSet.iInter fun _ => hm K
  have eq : L =ᵐ[μ] T := by
    filter_upwards [h] with ω hω
    simp only [L, Set.mem_iUnion, Set.mem_iInter, ← eventually_atTop]
    constructor
    · intro hel
      obtain ⟨k,h1,h2⟩ := (hel.and hω).exists
      exact h2.mp h1
    · intro ht
      exact hω.mono fun _ he => he.mpr ht
  rw [← measure_congr eq]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hL hm ?_
  filter_upwards [h, eq] with ω hω he
  rwa [he]

lemma transferGrid {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {B : LatEdge d → Ω → Finset ℝ} (hr : ∀ e ω, ∀ u ∈ B e ω, 0 < u ∧ u ≤ β)
    (hm : ∀ e s t, Measurable (clockCount B e s t)) (hp : Pois β μ B)
    (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ) (ht : Hide801.Sorted β N t)
    (hc : ∀ u A, MeasurableSet A → Measurable (fun w => Hide801.num N e t w u A))
    (hl : Usha409.countLaw β ρ (Hide801.num N e t)) {ι : Type} [Fintype ι]
    (u : ι → E d l) (a b : ι → ℝ) (F : Perm (X d l) → (ι → ℕ) → Prop) :
    ρ.real {w | F (Hide801.endp N e w) (fun i => Hide801.num N e t w (u i) (Set.Ioc (a i) (b i)))} =
    μ.real {ω | F (sortedTorusPerm B (l+3) ω)
      (fun i => clockCount B (embEdge (L:=l+3) (u i)) (a i) (b i) ω)} := by
  let CW (K : ℕ) (w : W) (v : E d l) (i : Fin K) := Hide801.num N e t w v (Usha409.slot β K i)
  let CO (K : ℕ) := Usha409.cells (l:=l) β K B
  let S (K : ℕ) : Set (E d l → Fin K → ℕ) :=
    {q | F (Usha409.decode hd K q) (fun i => gridRead β K (a i) (b i) (q (u i)))}
  have ms (K : ℕ) : MeasurableSet (S K) := (Set.to_countable (S K)).measurableSet
  have mc (K : ℕ) : Measurable (CW K) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => hc _ _ measurableSet_Ioc
  have mo (K : ℕ) : Measurable (CO K) := Usha409.cells_meas β K hm
  have same (K : ℕ) : ρ (CW K ⁻¹' S K) = μ (CO K ⁻¹' S K) := by
    have law : ρ.map (CW K) = μ.map (CO K) :=
      Usha409.cells_law hβ μ B hm hp ρ (Hide801.num N e t) hc hl K
    rw [← Measure.map_apply (mc K) (ms K), ← Measure.map_apply (mo K) (ms K), law]
  have hw := gridMeasure ρ (fun K => CW K ⁻¹' S K)
    {w | F (Hide801.endp N e w) (fun i => Hide801.num N e t w (u i) (Set.Ioc (a i) (b i)))}
    (fun K => mc K (ms K)) (by
      refine Eventually.of_forall fun w => ?_
      have counts : ∀ᶠ K : ℕ in atTop, ∀ i, gridRead β K (a i) (b i) (CW K w (u i)) =
          Hide801.num N e t w (u i) (Set.Ioc (a i) (b i)) :=
        eventually_all.mpr fun i => gridRead_num hβ N e t ht w (u i) (a i) (b i)
      have dec : ∀ᶠ K : ℕ in atTop, Usha409.decode hd K (CW K w) = Hide801.endp N e w :=
        Usha409.eventual_decode hd hβ (N w) (e w) (t w) (ht w)
      filter_upwards [counts, dec] with K hk hk'
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hk', hk])
  have ho := gridMeasure μ (fun K => CO K ⁻¹' S K)
    {ω | F (sortedTorusPerm B (l+3) ω)
      (fun i => clockCount B (embEdge (L:=l+3) (u i)) (a i) (b i) ω)}
    (fun K => mo K (ms K)) (by
      have hae : ∀ᵐ ω ∂μ, ω ∉ SimulSet B β := by
        rw [ae_iff]
        simpa using measure_SimulSet_eq_zero hβ μ B hm hp
      filter_upwards [hae] with ω hω
      have counts : ∀ᶠ K : ℕ in atTop, ∀ i, gridRead β K (a i) (b i) (CO K ω (u i)) =
          clockCount B (embEdge (L:=l+3) (u i)) (a i) (b i) ω :=
        eventually_all.mpr fun i => gridRead_cells hβ hr ω (u i) (a i) (b i)
      have dec : ∀ᶠ K : ℕ in atTop, Usha409.decode hd K (CO K ω) = sortedTorusPerm B (l+3) ω :=
        gridDecode hd hβ hr hω
      filter_upwards [counts, dec] with K hk hk'
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hk', hk])
  exact congrArg ENNReal.toReal (tendsto_nhds_unique (hw.congr' (Eventually.of_forall same)) ho)




lemma eventualSet {α : Type} [MeasurableSpace α] (E : ℕ → Set α)
    (hm : ∀ l, MeasurableSet (E l)) :
    MeasurableSet {x | ∀ᶠ l in atTop, x ∈ E l} := by
  rw [show {x | ∀ᶠ l in atTop, x ∈ E l} = ⋃ n, ⋂ l ≥ n, E l by
    ext x
    simp only [Set.mem_ofPred_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter]]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun l =>
    MeasurableSet.iInter fun _ => hm l

lemma massEvent {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : ℕ → Set α} {A : Set α}
    (hm : ∀ l, MeasurableSet (E l))
    (h : ∀ᵐ x ∂μ, ∀ᶠ l in atTop, x ∈ E l ↔ x ∈ A) :
    Tendsto (fun l => μ.real (E l)) atTop (𝓝 (μ.real A)) := by
  let F := {x | ∀ᶠ l in atTop, x ∈ E l}
  have he : A =ᵐ[μ] F := by
    filter_upwards [h] with x hx
    change (x ∈ A) ↔ (∀ᶠ l in atTop, x ∈ E l)
    exact ⟨fun a => hx.mono fun _ he => he.mpr a, fun b => by
      obtain ⟨_,ha,hb⟩ := (hx.and b).exists
      exact ha.mp hb⟩
  rw [measureReal_congr he]
  apply (ENNReal.tendsto_toReal (measure_ne_top μ F)).comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (eventualSet E hm) hm
  filter_upwards [h,he] with x hx he'
  exact hx.mono fun _ hl => hl.trans he'

lemma twoLimits {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (E : ℕ → ℕ → Set α) (T : ℕ → α → Prop) (A : Set α)
    (hm : ∀ k l, MeasurableSet (E k l))
    (h : ∀ᵐ x ∂μ, ∀ k, ∀ᶠ l in atTop, x ∈ E k l ↔ T k x)
    (ht : ∀ x, ∀ᶠ k in atTop, T k x ↔ x ∈ A) :
    ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 (μ.real A)) ∧
      ∀ k, Tendsto (fun l => μ.real (E k l)) atTop (𝓝 (L k)) := by
  let F (k : ℕ) := {x | ∀ᶠ l in atTop, x ∈ E k l}
  have he : ∀ᵐ x ∂μ, ∀ k, x ∈ F k ↔ T k x := by
    filter_upwards [h] with x hx k
    exact ⟨fun hF => by
      obtain ⟨_,hp,hq⟩ := ((hx k).and hF).exists
      exact hp.mp hq, fun b => (hx k).mono fun _ a => a.mpr b⟩
  refine ⟨fun k => μ.real (F k), massEvent (fun k => eventualSet _ (hm k)) ?_, fun k =>
    massEvent (hm k) ?_⟩
  · filter_upwards [he] with x hx
    exact (ht x).mono fun k hk => (hx k).trans hk
  · filter_upwards [h, he] with x hx he'
    exact (hx k).mono fun _ a => a.trans (he' k).symm

def allHits {d n r : ℕ} (g : Fin r → Fin n) (z : Fin r → Lat d)
    (pat : Fin r → Fin r → ℕ) (v : Fin n) (φ : Perm (Lat d)) : Prop :=
  ∀ i j, g i = v → g j = v → ∀ k : ℕ, 0 < k →
    (hit φ (target g z v) (z i) (z j) k ↔ pat i j = k)

lemma shortLim {d n r : ℕ} (g : Fin r → Fin n) (z : Fin r → Lat d)
    (pat : Fin r → Fin r → ℕ) (φ : Fin n → Perm (Lat d)) :
    ∀ᶠ k in atTop, ((∀ i j, pat i j ≤ k) ∧ ∀ v, short g z pat k v (φ v)) ↔
      ∀ v, allHits g z pat v (φ v) := by
  have hb : ∀ᶠ k in atTop, ∀ i j, pat i j ≤ k :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  by_cases h : ∀ v, allHits g z pat v (φ v)
  · filter_upwards [hb] with k hk
    exact iff_of_true ⟨hk,fun v i j a b t ht _ => h v i j a b t ht⟩ h
  obtain ⟨v,hv⟩ := not_forall.mp h
  unfold allHits at hv
  simp only [not_forall] at hv
  obtain ⟨i,j,hi,hj,t,ht,hn⟩ := hv
  filter_upwards [eventually_ge_atTop t] with k hk
  exact iff_of_false (fun a => hn (a.2 v i j hi hj t ht hk)) h

lemma multMass {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Fin n → Set Ω) :
    (many n μ).real {ξ | ∀ v, ξ (some v) ∈ A v} = ∏ v, μ.real (A v) := by
  let F : Option (Fin n) → Set Ω := fun j => Option.elim j Set.univ A
  have hh : {ξ : copies n Ω | ∀ v, ξ (some v) ∈ A v} = Set.univ.pi F := by
    ext ξ
    constructor
    · intro a v _
      cases v with
      | none => exact Set.mem_univ _
      | some v => exact a v
    · exact fun a v => a (some v) (Set.mem_univ _)
  rw [hh, Measure.real, many, Measure.pi_pi, Fintype.prod_option]
  simp [F, ENNReal.toReal_prod, Measure.real, measure_univ]


lemma sameRoot {d n : ℕ} (c : ∀ l, Fin n → X d l)
    (hc : ∀ v w, v ≠ w → ∀ x, ∀ᶠ l in atTop, sh c l v x ≠ c l w)
    (S : ∀ l, Perm (X d l)) (φ : Fin n → Perm (Lat d))
    (hv : ∀ v x, ∀ᶠ l in atTop, S l (sh c l v x) = sh c l v (φ v x)) (v w : Fin n)
    (x y : Lat d) (k : ℕ) :
    ∀ᶠ l in atTop, d0 (S l) (sh c l v x) k = sh c l w y ↔
      v = w ∧ ((φ v) : Lat d → Lat d)^[k] x = y := by
  have h : ∀ t, ∀ᶠ l in atTop, d0 (S l) (sh c l v x) t =
      sh c l v (((φ v) : Lat d → Lat d)^[t] x) := by
    intro t
    induction t with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ t ih =>
      filter_upwards [ih,hv v (((φ v) : Lat d → Lat d)^[t] x)] with l hl he
      unfold d0 at *
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hl, he]
  filter_upwards [h k,labShift c hc v w (((φ v) : Lat d → Lat d)^[k] x) y] with l hl hs
  rw [hl]
  refine ⟨hs, ?_⟩
  rintro ⟨rfl,h'⟩
  rw [h']

lemma sameShort {d n r : ℕ} (g : Fin r → Fin n) (z : Fin r → Lat d)
    (pat : Fin r → Fin r → ℕ) (K : ℕ) (root : ∀ l, Fin r → X d l)
    (hp : ∀ i j, g i ≠ g j → pat i j = 0)
    (c : ∀ l, Fin n → X d l) (hr : ∀ l i, root l i = sh c l (g i) (z i))
    (hc : ∀ v w, v ≠ w → ∀ x, ∀ᶠ l in atTop, sh c l v x ≠ c l w)
    (S : ∀ l, Perm (X d l)) (φ : Fin n → Perm (Lat d))
    (hv : ∀ v x, ∀ᶠ l in atTop, S l (sh c l v x) = sh c l v (φ v x)) :
    ∀ᶠ l in atTop, J (root l) K (S l) = pat ↔
      (∀ i j, pat i j ≤ K) ∧ ∀ v, short g z pat K v (φ v) := by
  have h : ∀ᶠ l in atTop, ∀ i j, ∀ k ∈ Set.Iic K, d0 (S l) (root l i) k = root l j ↔
      g i = g j ∧ ((φ (g i)) : Lat d → Lat d)^[k] (z i) = z j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    apply (eventually_all_finite (Set.finite_Iic K)).mpr
    intro k _
    simp only [hr]
    exact sameRoot c hc S φ hv (g i) (g j) (z i) (z j) k
  filter_upwards [h] with l hl
  exact short_iff g z pat K _ _ φ hp hl

lemma allOfPath {d n : ℕ} {Ω : Type} {β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (c : ∀ l, Fin n → X d l) (bells : LatEdge d → Ω → Finset ℝ)
    (π : Ω → Perm (Lat d)) (B : ℕ → LatEdge d → copies n Ω → Finset ℝ)
    (hr : ∀ l e w, ∀ u ∈ B l e w, 0 < u ∧ u ≤ β)
    (hk : ∀ v e, ∀ᶠ l in atTop, ∀ ω, B l (embEdge (L:=l+3) (se c l v e)) ω =
      bells e (ω (some v))) (ξ : copies n Ω) (hs : ∀ l, ξ ∉ SimulSet (B l) β)
    (hx : ∀ v x, frozenEndsAt bells (ξ (some v)) x (π (ξ (some v)) x)) :
    ∀ v x, ∀ᶠ l in atTop, contTorusPerm (B l) β (l+3) hd ξ (sh c l v x) =
      sh c l v (π (ξ (some v)) x) := by
  intro v x
  have h := pathShift hβ c v B bells ξ (ξ (some v)) hr hs
    (fun e => (hk v e).mono fun _ he => he ξ) (hx v x)
  filter_upwards [h] with l hl
  rw [contTorusPerm_eq_sorted_of_not_Simul hβ (hr l) hd (hs l)]
  exact hl


def stamped {d n h : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (edge : Fin n → Fin h → LatEdge d) (s t : Fin n → Fin h → ℝ) (cnt : Fin n → Fin h → ℕ)
    (v : Fin n) (ω : Ω) : Prop :=
  ∀ j, clockCount bells (edge v j) (s v j) (t v j) ω = cnt v j

def chart {d n h : ℕ} {Ω : Type} (c : ∀ l, Fin n → X d l)
    (B : ℕ → LatEdge d → Ω → Finset ℝ)
    (edge : Fin n → Fin h → LatEdge d) (s t : Fin n → Fin h → ℝ) (cnt : Fin n → Fin h → ℕ)
    (l : ℕ) (ξ : Ω) : Prop :=
  ∀ v j, clockCount (B l) (embEdge (L:=l+3) (se c l v (edge v j))) (s v j) (t v j) ξ = cnt v j

lemma changeChart {d n h : ℕ} {Ω : Type} (c : ∀ l, Fin n → X d l)
    (B : ℕ → LatEdge d → copies n Ω → Finset ℝ) (bells : LatEdge d → Ω → Finset ℝ)
    (hk : ∀ v e, ∀ᶠ l in atTop, ∀ ω, B l (embEdge (L:=l+3) (se c l v e)) ω =
      bells e (ω (some v))) (edge : Fin n → Fin h → LatEdge d)
    (s t : Fin n → Fin h → ℝ) (cnt : Fin n → Fin h → ℕ) (ξ : copies n Ω) :
    ∀ᶠ l in atTop, chart c B edge s t cnt l ξ ↔
      ∀ v, stamped bells edge s t cnt v (ξ (some v)) := by
  have ht : ∀ᶠ l in atTop, ∀ v j, B l (embEdge (L:=l+3) (se c l v (edge v j))) ξ =
      bells (edge v j) (ξ (some v)) :=
    eventually_all.mpr fun v => eventually_all.mpr fun j =>
      (hk v (edge v j)).mono fun _ he => he ξ
  filter_upwards [ht] with l hl
  simp only [chart, stamped, clockCount, hl]

lemma chartM {d n h : ℕ} {Ω : Type} [MeasurableSpace Ω] (c : ∀ l, Fin n → X d l)
    {B : ℕ → LatEdge d → Ω → Finset ℝ} (hm : ∀ l e s t, Measurable (clockCount (B l) e s t))
    (edge : Fin n → Fin h → LatEdge d) (s t : Fin n → Fin h → ℝ)
    (cnt : Fin n → Fin h → ℕ) (l : ℕ) :
    MeasurableSet {ξ | chart c B edge s t cnt l ξ} := by
  unfold chart
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (hm _ _ _ _) measurable_const

lemma contMeas {d l r : ℕ} {Ω : Type} [MeasurableSpace Ω] {β : ℝ} (hd : 0 < d)
    {B : LatEdge d → Ω → Finset ℝ} (hm : ∀ e s t, Measurable (clockCount B e s t))
    (root : Fin r → X d l) (pat : Fin r → Fin r → ℕ) (K : ℕ) :
    MeasurableSet {ξ | J root K (contTorusPerm B β (l+3) hd ξ) = pat} := by
  let S := contTorusPerm B β (l+3) hd
  have e : {ξ | J root K (S ξ) = pat} =
      ⋃ σ : {σ : Perm (X d l) // J root K σ = pat}, {ξ | S ξ = σ.1} := by
    ext ξ
    rw [Set.mem_iUnion]
    exact ⟨fun hx => ⟨⟨S ξ,hx⟩,rfl⟩,fun ⟨σ,h⟩ =>
      show J root K (S ξ) = pat from (congrArg (J root K) h).trans σ.2⟩
  rw [e]
  exact MeasurableSet.iUnion fun σ => measurableSet_contTorusPerm_eq hm β (l+3) hd σ.1

def requirement {d n h r : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (π : Ω → Perm (Lat d)) (g : Fin r → Fin n) (z : Fin r → Lat d)
    (pat : Fin r → Fin r → ℕ) (edge : Fin n → Fin h → LatEdge d)
    (s t : Fin n → Fin h → ℝ) (cnt : Fin n → Fin h → ℕ) (v : Fin n) : Set Ω :=
  {ω | stamped bells edge s t cnt v ω ∧ allHits g z pat v (π ω)}


lemma chartLimit {d n h r : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {β : ℝ} (hd : 0 < d) (hβ : 0 < β) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ) (π : Ω → Perm (Lat d))
    (hp : ∀ᵐ ω ∂μ, ∀ x, frozenEndsAt bells ω x (π ω x))
    (c : ∀ l, Fin n → X d l)
    (hc : ∀ v w, v ≠ w → ∀ x, ∀ᶠ l in atTop, sh c l v x ≠ c l w)
    (g : Fin r → Fin n) (z : Fin r → Lat d) (root : ∀ l, Fin r → X d l)
    (hroot : ∀ l i, root l i = sh c l (g i) (z i))
    (pat : Fin r → Fin r → ℕ) (hpat : ∀ i j, g i ≠ g j → pat i j = 0)
    (edge : Fin n → Fin h → LatEdge d) (s t : Fin n → Fin h → ℝ)
    (cnt : Fin n → Fin h → ℕ)
    (B : ℕ → LatEdge d → copies n Ω → Finset ℝ)
    (hr : ∀ l e w, ∀ u ∈ B l e w, 0 < u ∧ u ≤ β)
    (hm : ∀ l e s t, Measurable (clockCount (B l) e s t))
    (hl : ∀ l, Pois β (many n μ) (B l))
    (hk : ∀ v e, ∀ᶠ l in atTop, ∀ ω, B l (embEdge (L:=l+3) (se c l v e)) ω =
      bells e (ω (some v))) :
    ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 (∏ v, μ.real
      (requirement bells π g z pat edge s t cnt v))) ∧
      ∀ k, Tendsto (fun l => (many n μ).real {ξ |
        J (root l) k (sortedTorusPerm (B l) (l+3) ξ) = pat ∧
          chart c B edge s t cnt l ξ}) atTop (𝓝 (L k)) := by
  let : IsProbabilityMeasure (many n μ) := by unfold many; infer_instance
  let φ (ξ : copies n Ω) (v : Fin n) := π (ξ (some v))
  let S (l : ℕ) (ξ : copies n Ω) := contTorusPerm (B l) β (l+3) hd ξ
  let E (k l : ℕ) := {ξ | J (root l) k (S l ξ) = pat ∧ chart c B edge s t cnt l ξ}
  let T (k : ℕ) (ξ : copies n Ω) := ((∀ i j, pat i j ≤ k) ∧
    ∀ v, short g z pat k v (φ ξ v)) ∧ ∀ v, stamped bells edge s t cnt v (ξ (some v))
  let A := {ξ : copies n Ω | ∀ v, ξ (some v) ∈ requirement bells π g z pat edge s t cnt v}
  have he (k l : ℕ) : MeasurableSet (E k l) :=
    (contMeas (β:=β) hd (hm l) _ _ k).inter (chartM c hm edge s t cnt l)
  have hS : ∀ᵐ ξ ∂(many n μ), ∀ l, ξ ∉ SimulSet (B l) β := by
    apply ae_all_iff.mpr
    intro l
    rw [ae_iff]
    simpa using measure_SimulSet_eq_zero hβ (many n μ) (B l) (hm l) (hl l)
  have hφ : ∀ᵐ ξ ∂(many n μ), ∀ v x, frozenEndsAt bells (ξ (some v)) x (φ ξ v x) := by
    apply ae_all_iff.mpr
    intro v
    have pr := measurePreserving_eval (fun _ : Option (Fin n) => μ) (some v)
    exact pr.quasiMeasurePreserving.ae hp
  have hL : ∀ᵐ ξ ∂(many n μ), ∀ k, ∀ᶠ l in atTop, ξ ∈ E k l ↔ T k ξ := by
    filter_upwards [hS,hφ] with ξ hξ hφ' k
    have hv := allOfPath hd hβ c bells π B hr hk ξ hξ hφ'
    have heq := sameShort g z pat k root hpat c hroot hc (fun l => S l ξ) (φ ξ) hv
    filter_upwards [heq,changeChart c B bells hk edge s t cnt ξ] with l hl hl'
    exact and_congr hl hl'
  have hA (ξ) : ∀ᶠ k in atTop, T k ξ ↔ ξ ∈ A := by
    filter_upwards [shortLim g z pat (φ ξ)] with k h
    change ((_ ∧ _) ∧ _) ↔ (∀ v, _ ∧ _)
    rw [h,forall_and,and_comm]
  obtain ⟨L,h1,h2⟩ := twoLimits (many n μ) E T A he hL hA
  rw [← multMass μ (requirement bells π g z pat edge s t cnt)]
  refine ⟨L,h1,fun k => (h2 k).congr' (Eventually.of_forall fun l => ?_)⟩
  apply measureReal_congr
  filter_upwards [hS] with ξ hξ
  simp only [E,S,Set.mem_ofPred_eq, contTorusPerm_eq_sorted_of_not_Simul hβ (hr l) hd (hξ l)]


def readout {d : ℕ} {W ι : Type} (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l)
    (t : ℕ → W → ℕ → ℝ) (u : ∀ l, ι → E d l) (A : ι → Set ℝ) (x : ι → ℕ) (l : ℕ) :=
  {w | ∀ i, Hide801.num (N l) (e l) (t l) w (u l i) (A i) = x i}

lemma readoutMeas {d : ℕ} {W ι : Type} [MeasurableSpace W] [Fintype ι]
    {N : ℕ → W → ℕ} {e : ∀ l, W → ℕ → E d l} {t : ℕ → W → ℕ → ℝ}
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => Hide801.num (N l) (e l) (t l) w u A))
    (u : ∀ l, ι → E d l) (A : ι → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (x : ι → ℕ) (l : ℕ) : MeasurableSet (readout N e t u A x l) := by
  rw [readout,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hm l _ _ (ha i)) measurable_const

lemma localLimit {d n h r : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {β : ℝ} (hd : 0 < d) (hβ : 0 < β) (hh : HitSmall d β)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ) (π : Ω → Perm (Lat d))
    (hr : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hmB : ∀ e s t, Measurable (clockCount bells e s t)) (hpB : Pois β μ bells)
    (hp : ∀ᵐ ω ∂μ, ∀ x, frozenEndsAt bells ω x (π ω x))
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Hide801.Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => Hide801.num (N l) (e l) (t l) w u A))
    (hl : ∀ l, Usha409.countLaw β ρ (Hide801.num (N l) (e l) (t l)))
    (c : ∀ l, Fin n → X d l)
    (hc : ∀ v w, v ≠ w → ∀ x, ∀ᶠ l in atTop, sh c l v x ≠ c l w)
    (g : Fin r → Fin n) (z : Fin r → Lat d) (root : ∀ l, Fin r → X d l)
    (hroot : ∀ l i, root l i = sh c l (g i) (z i))
    (pat : Fin r → Fin r → ℕ) (hpat : ∀ i j, g i ≠ g j → pat i j = 0)
    (edge : Fin n → Fin h → LatEdge d) (s b : Fin n → Fin h → ℝ)
    (cnt : Fin n → Fin h → ℕ) (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop)
    (hcv : Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0)) :
    Tendsto (fun l => ρ.real {w |
      J (root l) (cut l) (Hide801.endp (N l) (e l) w) = pat ∧
        w ∈ readout N e t (fun l (i : Fin n × Fin h) => se c l i.1 (edge i.1 i.2))
          (fun i => Set.Ioc (s i.1 i.2) (b i.1 i.2))
          (fun i => cnt i.1 i.2) l}) atTop
      (𝓝 (∏ v, μ.real (requirement bells π g z pat edge s b cnt v))) := by
  obtain ⟨B,hr',hm',hp',hk⟩ := labelClocks hr hmB hpB c hc
  let : IsProbabilityMeasure (many n μ) := by unfold many; infer_instance
  obtain ⟨L,hL,htl⟩ := chartLimit hd hβ bells π hp c hc g z root hroot pat hpat edge s b cnt
    B hr' hm' hp' hk
  let u (l) (i : Fin n × Fin h) := se c l i.1 (edge i.1 i.2)
  let a (i : Fin n × Fin h) := s i.1 i.2
  let b' (i : Fin n × Fin h) := b i.1 i.2
  let y (i : Fin n × Fin h) := cnt i.1 i.2
  let A := fun i => Set.Ioc (a i) (b' i)
  have hs (l) : Hide801.Law β ρ (Hide801.endp (N l) (e l)) :=
    Hide801.rawLaw hd hβ _ _ _ (ht l) (hm l) (hl l)
  refine gapSqueeze hh root pat _ hs (readout N e t u A y)
    (readoutMeas hm u A (fun _ => measurableSet_Ioc) y) cut hcut hcv L _ hL ?_
  intro K
  apply (htl K).congr'
  refine Eventually.of_forall fun l => ?_
  symm
  have eq := transferGrid hd hβ (hr' l) (hm' l) (hp' l) _ _ _ (ht l) (hm l)
    (hl l) (u l) a b' (fun σ R => J (root l) K σ = pat ∧ ∀ i, R i = y i)
  refine eq.trans ?_
  apply congrArg (many n μ).real
  ext ξ
  simp only [chart, Set.mem_ofPred_eq, Prod.forall, u, a, b', y]


lemma hidden {d : ℕ} {β : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    {ι : Type} [Fintype ι] (u : ∀ l, ι → E d l) :
    ∃ B : ∀ l, E d l → Set ℝ,
      (∀ l e, MeasurableSet (B l e) ∧ B l e ⊆ Set.Ioc 0 β) ∧
      (∀ l i, B l (u l i) = ∅) ∧
      Tendsto (fun l => ∑ x : E d l, volume.real (B l x)) atTop atTop := by
  let R (l) := Finset.univ.image (u l)
  let C (l) := (R l)ᶜ
  let B (l) (x : E d l) := if x ∈ C l then Set.Ioc 0 β else ∅
  refine ⟨B, fun l x => ?_, fun l i => ?_, ?_⟩
  · unfold B
    split
    · exact ⟨measurableSet_Ioc,Set.Subset.rfl⟩
    · exact ⟨MeasurableSet.empty,Set.empty_subset _⟩
  · simp [B, C, R]
  have eq (l) : (∑ x : E d l, volume.real (B l x)) = (C l).card * β := by
    have h (x : E d l) : volume.real (B l x) = if x ∈ C l then β else 0 := by
      unfold B
      split <;> simp [Real.volume_real_Ioc_of_le hβ.le]
    simp only [h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  simp only [eq]
  apply Tendsto.atTop_mul_const hβ
  refine tendsto_atTop_mono' atTop ?_ (volInf hd)
  filter_upwards [(volInf hd).eventually (eventually_ge_atTop (Fintype.card ι : ℝ))] with l hl
  have h1 : Fintype.card ι ≤ V d l := by exact_mod_cast hl
  have h2 : (R l).card ≤ Fintype.card ι := Finset.card_image_le.trans (by simp)
  have h3 : 3 * V d l ≤ Fintype.card (E d l) := by
    rw [card_E]
    exact Nat.mul_le_mul_right _ hd
  change (V d l : ℝ) ≤ ((R l)ᶜ.card : ℝ)
  rw [Finset.card_compl]
  exact_mod_cast (show V d l ≤ Fintype.card (E d l) - (R l).card by omega)

def pattern {r m : ℕ} (pat : Fin r → Fin r → ℕ) (a b : Fin m → Fin r) : Prop :=
  (∀ i, (∀ j, pat i j = 0) ↔ ∃ k, a k = i) ∧
  (∀ j, (∀ i, pat i j = 0) ↔ ∃ k, b k = j)

lemma rows {r m d l : ℕ} (root : Fin r → X d l) (k : ℕ) (σ : Perm (X d l))
    (a b : Fin m → Fin r) :
    event root k a b σ ↔ pattern (J root k σ) a b := by
  have row (i : Fin r) : k < gap root σ i ↔ ∀ j, J root k σ i j = 0 := by
    constructor
    · intro h j
      simp [J,not_le.mpr h]
    · intro h
      by_contra! he
      obtain ⟨hpos,_,⟨j,hj⟩,_⟩ := gap_spec root σ i
      have hz := h j
      rw [J,ite_eq_left ⟨he,hj⟩] at hz
      omega
  simp only [event,pattern,row]


def answer {d l r m : ℕ} (root : Fin r → X d l) (k : ℕ)
    (pat : Fin r → Fin r → ℕ) (a b : Fin m → Fin r) (τ : Perm (Fin m))
    (f : Bl491.Test m) (σ : Perm (X d l)) (p : Prop) : ℝ :=
  if J root k σ = pat ∧ event root k a b σ ∧ (∀ i, ends root σ (a i) (b (τ i))) ∧ p
  then f (fun i => (gap root σ (a i):ℝ)/V d l) (residual root σ) else 0

lemma splitMass {d l r m : ℕ} {β : ℝ}
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (root : Fin r → X d l) (k : ℕ) (pat : Fin r → Fin r → ℕ)
    (a b : Fin m → Fin r) (τ : Perm (Fin m)) (f : Bl491.Test m) (I : ℝ)
    {S : W → Perm (X d l)} (hs : Hide801.Law β ρ S) {C : Set W} (hm : MeasurableSet C) :
    let R := {w | J root k (S w) = pat ∧ w ∈ C}
    (∫ w, answer root k pat a b τ f (S w) (w ∈ C) ∂ρ) =
      (∫ w, R.indicator (1 : W → ℝ) w * err root k a b τ f I (S w) ∂ρ) +
        ρ.real R * (if pattern pat a b then I else 0) := by
  intro R
  let z := if pattern pat a b then I else 0
  let H := err root k a b τ f I
  have hR : MeasurableSet R := (gapSetMeas hs root k pat).inter hm
  have hi : Integrable (R.indicator (1 : W → ℝ)) ρ :=
    (integrable_const (1:ℝ)).indicator hR
  have hj : Integrable (fun w => R.indicator (1 : W → ℝ) w * H (S w)) ρ := by
    obtain ⟨M,hM⟩ := (Set.finite_range (fun σ => ‖H σ‖)).bddAbove
    have hf : Integrable (fun w => H (S w)) ρ :=
      Integrable.of_bound (hs H).1.aestronglyMeasurable M
        (ae_of_all ρ fun w => hM ⟨S w,rfl⟩)
    apply (hf.indicator hR).congr
    refine ae_of_all _ fun w => ?_
    by_cases hw : w ∈ R <;> simp [Set.indicator,hw]
  rw [← integral_indicator_one hR, ← integral_mul_const, ← integral_add hj (hi.mul_const z)]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  dsimp only [H, z]
  by_cases hw : J root k (S w) = pat ∧ w ∈ C
  · have hh : event root k a b (S w) ↔ pattern pat a b := by rw [rows,hw.1]
    rw [Set.indicator_of_mem (show w ∈ R from hw)]
    simp only [answer, err, Pi.one_apply, one_mul, hw.1, hw.2, hh, true_and, and_true]
    by_cases hp : pattern pat a b <;> simp [hp]
  · rw [Set.indicator_of_notMem (show w ∉ R from hw)]
    have hn : ¬(J root k (S w) = pat ∧ event root k a b (S w) ∧
        (∀ i, ends root (S w) (a i) (b (τ i))) ∧ w ∈ C) :=
      fun h => hw ⟨h.1,h.2.2.2⟩
    simp [answer, hn]

lemma restoreAvg {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    (P : Θ → ℕ → ℝ) (η : ℝ) {m : ℕ} (f : Bl491.Test m) :
    Bl491.avgTest ν P η f = (∫ t in Spacing485.cube m, ∫ θ,
      f (fun i => η * Spacing485.q t i)
        (fun j => η*(1-Spacing485.u t m)*P θ j) ∂ν) / (m.factorial:ℝ) := by
  unfold Bl491.avgTest
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change t ∈ Spacing485.cube m at ht
  simp only [Bl491.part, ht, ite_true, Fin.snoc_castSucc, Fin.snoc_last]



theorem finishMix {d : ℕ} (hd : 3 ≤ d) {β η : ℝ} (hβ : 0 < β) (he : η ∈ Set.Icc (0:ℝ) 1)
    (hh : HitSmall d β) (hmix : Mask847.MixClaim d β η)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Hide801.Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => Hide801.num (N l) (e l) (t l) w u A))
    (hl : ∀ l, Usha409.countLaw β ρ (Hide801.num (N l) (e l) (t l)))
    {r m : ℕ} {a b : Fin m → Fin r} (ha : Function.Injective a) (hb : Function.Injective b)
    (root : ∀ l, Fin r → X d l) (hir : ∀ᶠ l in atTop, Function.Injective (root l))
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (hcv : Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0))
    (pat : Fin r → Fin r → ℕ) (τ : Perm (Fin m)) (f : Bl491.Test m)
    (hf : Continuous (Function.uncurry f)) (bf : ∀ x y, |f x y| ≤ 1)
    {ι : Type} [Fintype ι] (u : ∀ l, ι → E d l)
    (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (x : ι → ℕ) {q : ℝ}
    (hq : Tendsto (fun l => ρ.real {w | J (root l) (cut l) (Hide801.endp (N l) (e l) w) =
        pat ∧ w ∈ readout N e t u A x l}) atTop (𝓝 q)) :
    Tendsto (fun l => ∫ w, answer (root l) (cut l) pat a b τ f (Hide801.endp (N l) (e l) w)
        (w ∈ readout N e t u A x l) ∂ρ) atTop
      (𝓝 (if pattern pat a b then q * Bl491.avgTest ν P η f else 0)) := by
  let S (l) := Hide801.endp (N l) (e l)
  let C := readout N e t u A x
  let R (l) := {w | J (root l) (cut l) (S l w) = pat ∧ w ∈ C l}
  let g (l) := (R l).indicator (1 : W → ℝ)
  have hC : ∀ l, MeasurableSet (C l) := readoutMeas hm u A hA x
  have hs (l) : Hide801.Law β ρ (S l) :=
    Hide801.rawLaw (by omega) hβ _ _ _ (ht l) (hm l) (hl l)
  have hg (l) : Hide801.TestBound (g l) := by
    have hR : MeasurableSet (R l) := (gapSetMeas (hs l) (root l) (cut l) pat).inter (hC l)
    refine ⟨(measurable_const (a := (1:ℝ))).indicator hR, ?_⟩
    intro w
    by_cases hw : w ∈ R l <;> simp [g, hw]
  obtain ⟨B,hB,hskip,hv⟩ := hidden hd hβ u
  let E := Fintype.equivFin ι
  let I := Bl491.avgTest ν P η f
  have hE : Tendsto (fun l => ∫ w, g l w * err (root l) (cut l) a b τ f I (S l w) ∂ρ)
      atTop (𝓝 0) := by
    refine Mask847.transfer hd hβ hh hmix N e t ht hm hl B hB hv root hir τ ha hb hc hcv
      hf bf (Bl491.avgBound bf) (Bl491.recover he hU hP hu hlaw hp hf bf)
      (k:=fun _ => Fintype.card ι) (fun l j => u l (E.symm j))
      (fun _ j => A (E.symm j)) (fun _ j => hA _) g hg ?_
    intro l w v hn hj
    have heq (i : ι) : Hide801.num (N l) (e l) (t l) w (u l i) (A i) =
        Hide801.num (N l) (e l) (t l) v (u l i) (A i) := by
      simpa only [E.symm_apply_apply,hskip,Set.sdiff_empty] using hn (E i)
    have he' : J (root l) (cut l) (S l w) = J (root l) (cut l) (S l v) := hj
    simp only [g,Set.indicator, R, Set.mem_ofPred_eq, he', C, readout, heq, Pi.one_apply]
  have h := hE.add (hq.mul_const (if pattern pat a b then I else 0))
  rw [zero_add, mul_ite, mul_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun l => ?_
  exact (splitMass (root l) (cut l) pat a b τ f I (hs l) (hC l)).symm



end Near492
end

open Near492 WindowParamsQ31

theorem Conjectures.EdgePublic.TothNeighborhoodClockJointCompletion : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let D := X
let H := E
let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

∀ (W0 : Type) [MeasurableSpace W0] (ρ : MeasureTheory.Measure W0) [MeasureTheory.IsProbabilityMeasure ρ]
 (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
let run := fun l w n =>
 ((List.range n).map (fun j => step l (e l w j))).reverse.prod
let endp := fun l w => run l w (N l w)

∀ (r m : ℕ) (a b : Fin m → Fin r), Function.Injective a → Function.Injective b →
∀ (L : ℕ) (root : ∀ l, Fin r → X l), (∀ l, L ≤ l → Function.Injective (root l)) →
∀ cut : ℕ → ℕ, Filter.Tendsto cut Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => (cut l:ℝ)/V l) Filter.atTop (nhds 0) →
let d0 := fun (l : ℕ) (σ : Equiv.Perm (X l)) x j =>
 Nat.iterate (σ : X l → X l) j x
let gap := fun (l : ℕ) (σ : Equiv.Perm (X l)) i =>
 ((List.range (V l+1)).filter (fun k => decide (0 < k ∧
  ∃ j, d0 l σ (root l i) k = root l j))).headD 0
let ends := fun (l : ℕ) (σ : Equiv.Perm (X l)) i j =>
 d0 l σ (root l i) (gap l σ i) = root l j
let J := fun (l : ℕ) (σ : Equiv.Perm (X l)) i j =>
 if gap l σ i ≤ cut l ∧ ends l σ i j then gap l σ i else 0
let event := fun (l : ℕ) (σ : Equiv.Perm (X l)) =>
 (∀ i, cut l < gap l σ i ↔ ∃ u, a u = i) ∧
 (∀ j, (∀ i, J l σ i j = 0) ↔ ∃ u, b u = j)
let residual := fun (l : ℕ) (σ : Equiv.Perm (X l)) (n : ℕ) =>
 let cnt := fun k : ℕ => ∑ x : X l, if k ≤ len l σ x ∧
   (∀ j : Fin r, ∀ u : Fin (V l), d0 l σ x u.val ≠ root l j)
   then (1:ℝ)/len l σ x else 0
 ((((Finset.range (V l+1)).filter (fun k => (n:ℝ) < cnt k)).sup id:ℕ):ℝ)/V l
∀ (τ : Equiv.Perm (Fin m)) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ),
 Continuous (Function.uncurry f) → (∀ x y, |f x y| ≤ 1) →
let cube := Set.Icc (0:Fin m → ℝ) (fun _ => 1)
let u := fun (t : Fin m → ℝ) (n : ℕ) =>
 ((0::(List.ofFn t).mergeSort (fun x y => decide (x ≤ y)))[n]?).getD 1
let q := fun t (i : Fin m) => u t (i.val+1)-u t i.val
let ideal := (∫ t in cube, ∫ θ, f (fun i => η*q t i)
 (fun j => η*(1-u t m)*P θ j) ∂ν)/(m.factorial:ℝ)
∀ (n h : ℕ) (g : Fin r → Fin n) (z : Fin r → D)
 (cent : ∀ l, Fin n → X l) (pat : Fin r → Fin r → ℕ)
 (edge : Fin n → Fin h → H) (s t : Fin n → Fin h → ℝ) (cnt : Fin n → Fin h → ℕ),
 (∀ i j, g i = g j → z i = z j → i = j) →
 (∀ i j, g i ≠ g j → pat i j = 0) →
let shift := fun l v (x : D) => fun j => cent l v j + (x j : ZMod (l+3))
(∀ l i, root l i = shift l (g i) (z i)) →
(∀ v w, v ≠ w → ∀ x : D, ∀ᶠ l in Filter.atTop, shift l v x ≠ cent l w) →
let target := fun v => Finset.univ.image z |>.filter (fun x => ∃ i, g i = v ∧ z i = x)
let localLaw := fun v => (μ {ω |
 (∀ j, count (edge v j) (s v j) (t v j) ω = cnt v j) ∧
 (∀ i j, g i = v → g j = v → ∀ k : ℕ, 0 < k →
  (hit ω (target v) (z i) (z j) k ↔ pat i j = k))}).toReal
let good := (∀ i, (∀ j, pat i j = 0) ↔ ∃ k, a k = i) ∧
 (∀ j, (∀ i, pat i j = 0) ↔ ∃ k, b k = j)
Filter.Tendsto (fun l => ∫ w,
 let σ := endp l w
 if J l σ = pat ∧ event l σ ∧ (∀ i, ends l σ (a i) (b (τ i))) ∧
  (∀ v j, num l w (shift l v (edge v j).1,(edge v j).2)
    (Set.Ioc (s v j) (t v j)) = cnt v j)
 then f (fun i => (gap l σ (a i):ℝ)/V l) (residual l σ) else 0 ∂ρ)
 Filter.atTop (nhds (if good then (∏ v, localLaw v)*ideal else 0)))) := by
  classical
  intro d hd
  obtain ⟨w,hw,hLong⟩ := Bl491.longMass d hd
  obtain ⟨u,_,hHit⟩ := Mark783.hits hd
  obtain ⟨v,_,hWin⟩ := exists_window_params_spec hd
  refine ⟨max w (max u v), hw.trans_le (le_max_left _ _), ?_⟩
  intro β hβ X₀ E₀ tip touches Ω m μ hμ bells count hr hm hpois quiet st
    π hπ hpath orbit hit free η D₀ H₀ X₁ E₁ V₁ st₁ len₁
    Θ mθ ν hν U P hU hP hu hlaw hp W mW ρ hρ N e t num ht hn hl run endp
    r m a b ha hb L root hinj cut hcut hcv dd gap ends J event residual τ f hf bf
    cube u₀ q ideal n h g z cent pat edge s b' cnt _ hpat shift hroot hcent target localLaw good
  obtain ⟨hwβ,huv⟩ := max_le_iff.mp hβ
  obtain ⟨huβ,hvβ⟩ := max_le_iff.mp huv
  have hβ0 : 0 < β := by linarith only [hw,hwβ]
  obtain ⟨he, he', htend⟩ := hLong β hwβ Ω μ bells hr hm hpois π hπ hpath
  obtain ⟨D,c,K,hD,hc,_,hs⟩ := hWin (M:=β+1) (by linarith only [hvβ])
  have sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β (β+1) D c :=
    (eventually_ge_atTop K).mono fun l h => hs l β h hvβ (by linarith)
  have hh := hHit β huβ
  have hmix : Mask847.MixClaim d β η := Mask847.maskedMix hd hβ0.le hh hD.le hc sp htend
  have haep : ∀ᵐ ω ∂μ, ∀ x, TothCapstone.frozenEndsAt bells ω x (π β ω x) := by
    have hpa := hpath β hβ0.le le_rfl
    rw [← ae_iff] at hpa
    filter_upwards [hpa] with ω hw x
    obtain ⟨s,_,hs,hs'⟩ := (hw x _).mp rfl
    exact ⟨s,hs,fun e he u hu => hs' e he u hu (hr e ω u hu).2⟩
  have hlocal := localLimit (by omega : 0 < d) hβ0 hh bells (π β) hr hm hpois haep
    N e t ht hn hl cent hcent g z root hroot pat hpat edge s b' cnt cut hcut hcv
  have hs' := finishMix hd hβ0 ⟨he.le,he'⟩ hh hmix hU hP hu hlaw hp N e t ht hn hl
    ha hb root ((eventually_ge_atTop L).mono hinj) cut hcut hcv pat τ f hf bf
    (fun l (i : Fin n × Fin h) => se cent l i.1 (edge i.1 i.2))
    (fun i => Set.Ioc (s i.1 i.2) (b' i.1 i.2)) (fun _ => measurableSet_Ioc)
    (fun i => cnt i.1 i.2) hlocal
  rw [restoreAvg] at hs'
  simp only [answer,readout,Set.mem_ofPred_eq,Prod.forall] at hs'
  convert hs' using 1 <;> congr!
  all_goals funext σ
  all_goals simp only [J, event, Mark783.event, Mark783.J]
  all_goals congr!
  rw [Mark783.J]
  congr!
