import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book039
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

def Job.test (m : Job F r t J L K N) (P : ℕ) (z : F) (j : ℤ) : Test F r t :=
  coefficient P (powered P m.A) m.B z j

def Job.evalAt (m : Job F r t J L K N) (p : Params) (z : F) (j : ℤ) (q : Task m p) :=
  q.s.observe p.P (q.R.vertex m.v) (m.test p.P z j)

def Job.pairs (m : Job F r t J L K N) (P : ℕ) (u : Entry F r t K N) (j : ℤ) :=
  (Motion.pairs P m.d m.e j).filter
    (fun i => 0 ≤ fusedEnergy u.a m.x.a i.1 ∧ 0 ≤ fusedEnergy u.b m.x.b i.2)

private theorem Task.prepare (q : Task m p) (a : q.s.St) (c : q.s.Ct)
    (ha : a ∈ q.rest.stations) (he : q.rest.positions.Perm (a.pos :: c.positions))
    (hc : c.inserts ⊆ q.rest.inserts) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) :
      let A := powered p.P m.A
      let B := m.B
      a.pos ^ p.P ∈ A ∧ a.pos ∈ B ∧ q.mover.pos ^ p.P ∉ A ∧ q.mover.pos ∉ B ∧
        c.Fixed p.P (A.erase (a.pos ^ p.P)) (B.erase a.pos) := by
  rw [← q.sites, ← q.inserts, hP]
  have hv := q.move.distinct q.valid
  have ht : a.pos ∉ c.sites := fun h =>
    (List.nodup_cons.mp (he.nodup_iff.mp hv.1)).1 (List.mem_toFinset.mp h)
  have hs : c.sites ⊆ q.rest.sites := fun i hi =>
    List.mem_toFinset.mpr (he.mem_iff.mpr (.tail _ (List.mem_toFinset.mp hi)))
  have hb := q.rest.mem_inserts ha
  exact ⟨mem_image_of_mem _ (q.rest.inserts_sub hb), hb, (powered_iff _ _ _ _).not.mpr hv.2,
    fun h => hv.2 (q.rest.inserts_sub h), c.fixed_erase d l a.pos ht _ _ hs
      (fun i hi => mem_erase.mpr ⟨fun h => ht (h ▸ c.inserts_sub hi), hc hi⟩)⟩

theorem Job.absorb (q₀ : Task m p) (rec : m.Subtasks p ν) (hn : m.n ≤ p.U) (safe : Covers m.a.ports m.v (p.U - m.n))
    (a : Entry F r t K N) (ha : a ∈ m.tail) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (j : ℤ) (hj : j ≤ if a.role = .collector then (p.g * m.threshold p : ℕ) else 0) :
    m.Solvable p ν (m.evalAt p a.pos j) := by
  obtain ⟨ls, rs, hxs⟩ := List.append_of_mem ha
  let I := m.pairs p.P a j
  let M (i : I) := m.a.edit m.v (a.merge m.x i.val :: (ls ++ rs))
  have cont (i : I) : ∃ f : Script F r t J L K N, f.Ordered ν m.n p.U ∧
      Fintype.card f.I ≤ p.limit F ^ (m.fuel p - 1) ∧ f.Resumes p (M i) m.v := by
    refine rec.resume _ _ (a.merge m.x i.val) (ls ++ rs) _ (by simp [M, Record.edit]) ?_ hn safe ?_
    · simp only [Entry.merge, m.active]; split_ifs <;> simp
    · simp only [fuel, hxs, List.length_append, List.length_cons]; omega
  choose f hf hc hg using cont
  have size : Fintype.card I ≤ p.fan F := by
    have bound : j ≤ (p.g * (p.P * p.D + p.D + 2 * p.P * p.H) : ℕ) := by
      have ht := q₀.move.threshold_le (H := p.H) (P := p.P) (q₀.room _ .refl)
      change m.threshold p ≤ _ at ht
      have := Nat.mul_le_mul_left p.g ht
      split_ifs at hj <;> omega
    obtain ⟨hA, hB⟩ := (q₀.s.scene.cell (q₀.R.vertex m.v)).order_bounds q₀.s.scene.level
      (q₀.room _ .refl _).2
    rw [q₀.orderA] at hA
    rw [q₀.orderB] at hB
    rw [Fintype.card_coe]
    refine (card_filter_le _ _).trans ((pairs_card hA hB bound).trans ?_)
    unfold Params.fan width
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  let sig := rotSign (m.x::ls) a
  let res := Script.sum (fun _ : I => (1 : F)) f
  refine ⟨res.times sig, Script.ordered_sum (fun _ : I => (1 : F)) f hf,
    (Script.card_sum (fun _ : I => (1 : F)) f hc).trans (Nat.mul_le_mul_right _ size), fun q => ?_⟩
  let v := q.R.vertex m.v
  let b := q.mover
  obtain ⟨xs, ys, u, er, hl, hu, hr⟩ := split_match (hxs ▸ q.rows.2)
  let c : q.s.Ct := ⟨q.rest.ports, xs++ys⟩
  let s := q.s.reord v (b::xs) [u] ys
  have here : (q.s.scene.cell v).stations = (b::xs) ++ u :: ys := by simp [v, b, q.here, Cell.insert, er]
  obtain ⟨upd, eqn⟩ := q.match'.rotate (p := p) q.valid m.v (b::xs) ys u (m.x::ls) rs a here
    (.cons q.rows.1 hl) hr hu
  have loc : s.scene.cell v = (c.insert b).insert u := by simp [s, reord, put, Scene.put, v, q.here, Cell.insert, c]
  have moved : b.label.role = .active m.n := q.rows.1.role.trans m.active
  have other (w) (h : w ≠ v) : s.scene.cell w = q.s.scene.cell w := by
    simp [s, reord, put, Scene.put, h]
  have idle' : ∀ w ∈ u :: c.stations, idle q.allowed v w := by
    intro w hw
    apply q.others
    rw [er]; exact List.perm_middle.mem_iff.mpr hw
  have ready : s.Ready v (u :: c.stations) := by
    refine ⟨fun w h => (idle' w h).1, fun w hw z hz => ?_⟩
    rw [other _ hw] at hz
    exact (q.away _ hw _ hz).1
  have hperm : q.rest.positions.Perm (u.pos :: c.positions) := by
    simp only [Cell.positions, er, c, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact List.perm_middle
  have hm : u ∈ q.rest.stations := by rw [er]; simp
  have hc : c.inserts ⊆ q.rest.inserts := by
    simp only [Cell.inserts, c, er, List.map_append, List.map_cons, List.toFinset_append, List.toFinset_cons]
    exact union_subset_union Subset.rfl (subset_insert _ _)
  obtain ⟨HA, HB, HA', HB', fixed⟩ := q.prepare _ _ hm hperm hc d l hP
  have eA : (s.scene.cell v).orderA s.scene.level = m.d := by
    rw [← q.orderA, loc, q.here]
    simp only [Cell.orderA, s, reord, put, Scene.put, Cell.insert, c, er, sumA, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, b]
    omega
  have eB : (s.scene.cell v).orderB = m.e := by
    rw [← q.orderB, loc, q.here]
    simp only [Cell.orderB, s, reord, put, Scene.put, Cell.insert, c, er, sumB, List.map_cons, List.sum_cons, List.map_append, List.sum_append, b]
    omega
  let U (i : I) := mergeAt u b (u.label.join b.label) i.val
  let Q (i : I) := s.put v (c.insert (U i))
  have pairs : merges p.P u b ((s.scene.cell v).orderA s.scene.level) (s.scene.cell v).orderB j = I := by
    rw [eA, eB]
    simp only [I, merges, Job.pairs, hu.left, hu.right, b, q.rows.1.left, q.rows.1.right]
  have update (i : I) : Update p.P p.g p.H p.U q.R q.β q.β s (Q i) (M i) [] := by
    have hb : j ≤ if u.label.role = .collector then (p.g * (energyOf p.P b + 2 * p.P * p.H) : ℕ) else 0 := by
      rw [hu.role]; exact hj
    have hstep : s.Step p.P p.g p.H p.U (Q i) :=
      .merge _ _ _ _ _ _ loc moved ready _ _ (by erw [pairs]; exact i.property) hb
    refine ⟨.single hstep, upd.valid.merge v c u b _ loc moved ready i.val, ?_, Outside.put _ (Set.mem_range_self m.v) _⟩
    have step := upd.match'.edit m.v (c.insert (U i)) (a.merge m.x i.val :: (ls++rs))
      (by rw [loc]; rfl) (.cons (hu.merge q.rows.1 (by rw [moved]; simp) _) (List.rel_append hl hr)) s.expired
    simp only [Record.edit, Function.update_idem] at step
    exact step
  have branch (i : I) : (f i).Executes p.P p.g p.H p.U q.R q.β s q.allowed ((Q i).value p.P) := by
    let w := (q.toWorld.next upd).next (update i)
    have e : (Q i).scene.cell v = c.insert (U i) := by
      simp only [Q, put, Scene.put]
      erw [Function.update_self]
    have away z (hz : z ≠ v) : (Q i).scene.cell z = q.s.scene.cell z := by
      exact (Function.update_of_ne hz (c.insert (U i)) s.scene.cell).trans (other z hz)
    have h := hg i w c (U i) e (fun x hx => idle' x (.tail _ hx)) (by
      intro z hz y hy
      change y ∈ ((Q i).scene.cell z).stations at hy
      rw [away z hz] at hy
      exact q.away _ hz _ hy)
    exact h.prior (update i)
  have value : s.observe p.P v (m.test p.P a.pos j) = fun x => ∑ i : I, (1 : F) * (Q i).value p.P x := by
    have e := s.scene.merge d l v c u b loc (u.label.join b.label) _ _
      (by rwa [← hP]) HB (by rwa [← hP]) HB' (by rwa [← hP]) j
    rw [← hP] at e
    dsimp only at e
    erw [pairs, hu.pos] at e
    funext x
    unfold observe Job.test
    rw [funext e, trace_sum]
    simp only [one_mul]
    rfl
  have h := Script.executes_sum (fun _ : I => (1 : F)) f _ branch
  rw [← value] at h
  change (res.times sig).Executes _ _ _ _ _ _ _ _ (q.s.observe _ _ _)
  rw [eqn (m.test p.P a.pos j) (coefficient_signed _ _ _ _ _)]
  exact (h.prior upd).times _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Gate

open Finset Motion Stage Function
open scoped Classical
variable {F J L K N : Type} [Field F] [Fintype F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

variable (G : Gate m)

def result (P : ℕ) (key : K) (j : ℤ) (i : G.indices P j) :=
  m.a.cross m.v G.w G.i m.x key i.2.1.val (G.root P i.2.2.2) i.height i.2.2.1.val

variable (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) (hF : p.M * (2 * p.D + 1) < Fintype.card F)
  (j : ℤ) (hj : m.threshold p ≤ -j)

def out (q : Task m p) (i : G.indices p.P j) := q.s.advance (G.path d l hP hF j hj q)
  (q.R.vertex m.v) (q.R.vertex G.w) (q.R.edge G.i) (G.near q) (G.far q) (lowering F r) i

theorem enact (q : Task m p) (hn : m.n < p.U) (k : K) (i : G.indices p.P j) :
    Update p.P p.g p.H p.U q.R q.β (allocate q.β q.s.hidden.length k) q.s
      (G.out d l hP hF j hj q i) (G.result p.P k j i) [(k, m.x.b)] := by
  let a := G.path d l hP hF j hj q
  have ha : q.mover.label.role = .active m.n := q.rows.1.role.trans m.active
  have hv : q.s.scene.cell (q.R.vertex m.v) = ((G.near q).plug (q.R.edge G.i) a.z).insert q.mover := by
    change _ = ((G.near q).plug _ G.z).insert _
    rw [G.near_eq, q.here]
  have hw := (G.far_eq q).symm
  have ne := q.R.vertex.injective.ne G.ne
  have step : q.s.Step p.P p.g p.H p.U (G.out d l hP hF j hj q i) :=
    .cross _ _ _ _ _ _ _ a _ i m.n hv hw ne (q.match'.level G.i) rfl ha hn q.move.ready rfl
  have fresh₁ : i.2.1.val ∉ ((G.near q).plug (q.R.edge G.i) G.z).positions := by
    rw [G.near_eq]
    intro h
    have h' : i.2.1.val ∈ q.rest.sites := List.mem_toFinset.mpr h
    rw [q.sites] at h'
    exact (mem_sdiff.mp i.2.1.property).2 h'
  have fresh₂ : G.root p.P i.2.2.2 ∉ ((G.far q).plug (q.R.edge G.i) G.y).positions := by
    rw [G.far_eq]
    intro h
    have h' : G.root p.P i.2.2.2 ∈ (q.s.scene.cell (q.R.vertex G.w)).sites := List.mem_toFinset.mpr h
    rw [q.match'.sites] at h'
    exact (mem_sdiff.mp (mem_image.mp i.2.2.2.property).choose_spec.1).2 h'
  exact ⟨.single step,
    q.valid.advance _ _ _ _ _ _ a _ i m.n hv hw ne ha hn q.move.ready fresh₁ fresh₂,
    q.match'.advance a _ _ _ _ _ i m.x k hv hw G.ne (by rw [m.row]; rfl) (by rw [ha]; simp),
    Outside.advance a (Set.mem_range_self m.v) (Set.mem_range_self G.w) (Set.mem_range_self G.i)
      _ _ _ i k⟩

theorem follows (q : Task m p) (hn : m.n < p.U) (k : K) (i : G.indices p.P j)
    (S : Script F r t J L K N) (hS : S.Resumes p (G.result p.P k j i) G.w) :
    q.executes (S.prepend [(k, m.x.b)]) ((G.out d l hP hF j hj q i).value p.P) := by
  let a := G.path d l hP hF j hj q
  let u := G.enact d l hP hF j hj q hn k i
  let w := q.toWorld.next u
  let z := G.out d l hP hF j hj q i
  let v := q.R.vertex G.w
  let c : z.Ct := (q.s.scene.cell v).pull Prod.fst id
  let arrives := a.arrives (q.mover.label.take q.s.hidden.length) (lowering F r) i
  have he : z.scene.cell v = c.insert arrives := by
    simp only [z, out, v, Stage.advance, Scene.crossed, update_self, Passage.right]
    change (((G.far q).plug _ G.y).pull Prod.fst id).insert _ = _
    rw [G.far_eq]; rfl
  have hi : ∀ x ∈ c.stations, idle q.allowed v x := by
    intro x hx
    obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
    exact q.away _ (q.R.vertex.injective.ne G.ne.symm) x hxin
  have other : ∀ j, j ≠ v → ∀ x ∈ (z.scene.cell j).stations, idle q.allowed j x := by
    intro y hy x hx
    change y ≠ q.R.vertex G.w at hy
    simp only [z, out, Stage.advance, Scene.crossed, update_of_ne hy] at hx
    by_cases h : y = q.R.vertex m.v
    · subst y
      rw [update_self] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨rfl, fun _ h => by cases h⟩
      · obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
        exact q.others x hxin
    rw [update_of_ne h] at hx
    obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
    exact q.away y h x hxin
  exact (hS w c arrives he hi other).before u

theorem value (q w : Task m p) :
    m.evalAt p G.z j q = fun x =>
      ∑ i : G.indices p.P j, (G.path d l hP hF j hj w).signed w.s.scene.level (G.near w) (G.far w) d l hP i *
        (G.out d l hP hF j hj q i).value p.P x := by
  let a := G.path d l hP hF j hj q
  have hv : q.s.scene.cell (q.R.vertex m.v) = ((G.near q).plug (q.R.edge G.i) a.z).insert q.mover := by
    change _ = ((G.near q).plug _ G.z).insert _
    rw [G.near_eq, q.here]
  obtain ⟨hl, hr, other⟩ := G.available_ports q
  have h := q.s.scene.cross a _ _ _ _ _ (Tag.leave q.s.hidden.length) (q.mover.label.take q.s.hidden.length)
    d l hP (G.fits d l hP hF j hj q) (q.R.vertex.injective.ne G.ne)
    (q.match'.level G.i) hv (G.far_eq q).symm hl hr other
  funext x
  change traceStack t x q.s.hidden (q.s.scene.observe p.P (q.R.vertex m.v) a.coeff) = _
  rw [funext h, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_mul, G.uniform d l hP hF j hj q w i]
  rfl

include hP hF hj in
theorem exit (w : Task m p) (rec : m.Subtasks p ν) (hn : m.n < p.U)
    (safe : Covers m.a.ports G.w (p.U - (m.n + 1))) :
    m.Solvable p ν (m.evalAt p G.z j) := by
  let I := G.indices p.P j
  let k := ν m.n
  let f (i : I) := (G.path d l hP hF j hj w).signed w.s.scene.level (G.near w) (G.far w) d l hP i
  obtain ⟨_, _, hnear, _, hlen⟩ := G.room w
  have decr : (p.U - (m.n + 1)) * (p.M + 1) + (m.a.rows G.w).length < m.fuel p := by
    unfold Job.fuel
    rw [show p.U - m.n = (p.U - (m.n + 1)) + 1 by omega, add_mul]
    omega
  have size : Fintype.card I ≤ p.fan F := by
    have card (s : Finset F) : s.card ≤ Nat.card F + 1 := by
      rw [Nat.card_eq_fintype_card]; exact (card_le_univ s).trans (by omega)
    apply hop_card _ _ _ _ _ _ _ (card _) (card _)
    · omega
    · omega
    · omega
  have cont (i : I) : ∃ S : Script F r t J L K N, S.Ordered ν (m.n + 1) p.U ∧
      Fintype.card S.I ≤ p.limit F ^ (m.fuel p - 1) ∧ S.Resumes p (G.result p.P k j i) G.w := by
    let x := m.x.taken k (G.root p.P i.2.2.2) i.2.2.1.val
    refine rec.resume _ _ x (m.a.rows G.w) _ ?_ ?_ (by omega) safe decr
    · simp [result, Record.cross, x]
    · exact .inl (by simp [x, Entry.taken, m.active, Role.clock])
  choose S hS hc hf using cont
  let prog i := (S i).prepend [(k, m.x.b)]
  have order (i) : (prog i).Ordered ν m.n p.U := (hS i).emit _
  refine ⟨Script.sum f prog, Script.ordered_sum f prog order,
    (Script.card_sum f prog hc).trans (Nat.mul_le_mul_right _ size), fun q => ?_⟩
  rw [G.value d l hP hF j hj q w]
  exact Script.executes_sum f prog _ (fun i => G.follows d l hP hF j hj q hn k i (S i) (hf i))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Gate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params} {ν : ℕ → K}

theorem Record.select (a : Record F r t J L K N) (v : J) (z : F) (safe : Covers a.ports v p.U)
    (complete : ∀ m : Job F r t J L K N, m.n = 0 → Covers m.a.ports m.v p.U → m.Solves p ν) :
    ∃ f : Script F r t J L K N, f.Ordered ν 0 p.U ∧ f.Runs a p.P p.g p.H p.U p.M p.D v z ∧
      Fintype.card f.I ≤ p.limit F ^ ((p.U + 1) * (p.M + 1)) := by
  by_cases h : (z, Role.active 0) ∈ (a.rows v).map (fun u => (u.pos, u.role))
  swap
  · refine ⟨Script.pure a, Script.ordered_pure _ (Nat.zero_le _), ?_,
      by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _⟩
    intro V E T X _ _ R β s src dst match' _ valid _ calm
    apply Script.executes_pure (.refl match' valid) calm
    intro j hj
    refine ⟨hj, ?_⟩
    rintro rfl
    obtain ⟨u, hu, he, n, hn⟩ := hj
    have hn' := calm _ u hu
    rw [hn] at hn'
    change n = 0 at hn'
    apply h
    rw [← match_role (match'.rows v)]
    exact List.mem_map.mpr ⟨u, hu, Prod.ext he (hn.trans (by rw [hn']))⟩
  obtain ⟨e, he, hz, hn⟩ : ∃ e ∈ a.rows v, e.pos = z ∧ e.role = .active 0 := by
    simpa only [List.mem_map, Prod.mk.injEq] using h
  obtain ⟨l, b, hs⟩ := List.append_of_mem he
  let m : Job F r t J L K N :=
    ⟨a.edit v (e::(l++b)), v, e, l++b, 0, by simp [edit], hn⟩
  have bounded : m.Bounded p ν (p.limit F ^ ((p.U + 1) * (p.M + 1))) (fun q => q.s.value p.P) := by
    by_cases h : Nonempty (Task m p)
    · obtain ⟨q⟩ := h
      have e := (q.match'.rows m.v).length_eq
      rw [m.row, List.length_cons] at e
      have len := ((q.room _ .refl) (q.R.vertex m.v)).1
      simp only [Cell.positions, List.length_append, List.length_map] at len
      have lim : m.fuel p ≤ (p.U + 1) * (p.M + 1) := by
        unfold Job.fuel
        rw [show m.n = 0 from rfl, Nat.sub_zero, add_mul]
        omega
      obtain ⟨f, hf, hc, ht⟩ := complete m rfl safe
      exact ⟨f, hf, hc.trans (Nat.pow_le_pow_right (p.limit_pos F) lim), ht⟩
    · exact Job.vacuous (pow_pos (p.limit_pos F) _) (Nat.zero_le _) h _
  obtain ⟨f, hf, hh, ht⟩ := bounded
  refine ⟨f.times (rotSign l e), hf, ?_, hh⟩
  intro V E T X _ _ R β s src dst hm hl hv hroom calm
  let A := pending s \ {(R.vertex v, z)}
  let world : World p a := ⟨T, X, V, E, R, β, s, src, dst, A, hm, hl, hv, hroom⟩
  obtain ⟨xs, ys, u, here, hxs, hu, hys⟩ := split_match (hs ▸ hm.rows v)
  obtain ⟨upd, eqn⟩ := hm.rotate (p := p) hv v xs ys u l b e here hxs hys hu
  let s' := s.reord (R.vertex v) xs [u] ys
  let c : s.Ct := ⟨(s.scene.cell (R.vertex v)).ports, xs++ys⟩
  have loc : s'.scene.cell (R.vertex v) = c.insert u := by simp [s', reord, put, Scene.put, c, Cell.insert]
  have old (j : V) (x : s.St) (hx : x ∈ (s.scene.cell j).stations) (h : (j, x.pos) ≠ (R.vertex v, z)) :
      idle A j x := ⟨calm _ _ hx, fun n hn => ⟨⟨x, hx, rfl, n, hn⟩, h⟩⟩
  have rest : ∀ x ∈ c.stations, idle A (R.vertex v) x := by
    intro x hx
    apply old
    · rw [here]; exact List.perm_middle.mem_iff.mpr (.tail _ hx)
    · have hh := upd.valid.distinct (R.vertex v)
      erw [loc, Cell.positions_insert, List.nodup_cons] at hh
      intro h
      have he := (congrArg Prod.snd h).trans (hu.pos.trans hz).symm
      exact hh.1 (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, he⟩))
  have away : ∀ j, j ≠ R.vertex v → ∀ x ∈ (s'.scene.cell j).stations, idle A j x := by
    intro j hj x hx
    simp only [s', reord, put, Scene.put, update_of_ne hj] at hx
    exact old j x hx (fun h => hj (congrArg Prod.fst h))
  let q : Task m p := ⟨world.next upd, c, u, loc, rest, away⟩
  have lower : f.Executes p.P p.g p.H p.U R β s' A (s'.value p.P) := ht q
  have he := eqn forms forms_signed
  rw [observe_forms, observe_forms] at he
  rw [he]
  exact (lower.prior upd).times _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

abbrev Job.choices (m : Job F r t J L K N) (p : Params) (c : F) :=
  Σ z : m.A, Fin (orders m.seams c (m.order p.P) p.g (m.threshold p) z.val)

def Job.degree (m : Job F r t J L K N) (p : Params) (c : F) (i : m.choices p c) : ℤ :=
  (i.2.val : ℤ) - m.order p.P i.1.val

private theorem Task.collector (q : Task m p) :
    ∃ a ∈ m.tail, a.role = .collector := by
  obtain ⟨c, hc, h⟩ := q.move.collector q.valid
  have he : (c.pos, Role.collector) ∈ m.tail.map (fun a => (a.pos, a.role)) := by
    rw [← match_role q.rows.2]
    exact List.mem_map.mpr ⟨c, hc, by rw [h]⟩
  obtain ⟨a, ha, h⟩ := List.mem_map.mp he
  exact ⟨a, ha, congrArg Prod.snd h⟩

private theorem Task.choices_le (q : Task m p) (c : F) :
    Fintype.card (m.choices p c) ≤ p.M * window p.P p.g p.H p.D := by
  have room := q.room _ .refl
  have hd : ∀ i, m.order p.P i ≤ p.P * p.D + p.D := by
    intro i
    have e := q.move.order_le (P := p.P) room i
    change poleOrder _ ((q.s.scene.cell (q.R.vertex m.v)).orderA q.s.scene.level)
      (q.s.scene.cell (q.R.vertex m.v)).orderB q.rest.inserts i ≤ _ at e
    rw [q.orderA, q.orderB, q.inserts] at e
    exact e
  exact orders_card hd (q.move.threshold_le room) (q.sites ▸ (q.move.room room).1)

private theorem Job.interpolate (q₀ : Task m p) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (c : Entry F r t K N) (hc : c ∈ m.tail) :
    ∃ f : m.choices p c.pos → F, ∀ q : Task m p, ∀ x : q.X,
      q.s.value p.P x = ∑ i, f i * m.evalAt p i.1.val (m.degree p c.pos i) q x := by
  rcases p with ⟨P, g, H, U, M, D⟩
  change P = d ^ l at hP
  subst P
  let p : Params := ⟨d ^ l, g, H, U, M, D⟩
  have hc' : c.pos ∈ m.B := List.mem_toFinset.mpr (List.mem_map_of_mem hc)
  have hd : c.pos ∉ m.seams := by
    rw [← q₀.seams]
    exact disjoint_left.mp (q₀.rest.disjoint (q₀.move.distinct q₀.valid).1) (q₀.inserts.symm ▸ hc')
  have hg : m.seams.card ≤ g := by
    have e := q₀.layout.degree (q₀.R.vertex m.v)
    rw [Stage.ports, q₀.here] at e
    rw [← q₀.seams]
    exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans e)
  have hz : m.x.pos ∉ m.A := by rw [← q₀.sites]; exact (q₀.move.distinct q₀.valid).2
  obtain ⟨f, hf⟩ := reconstruct_cells (r := r) (t := t) d l m.d m.e m.A m.B m.seams
    subset_union_left subset_union_right c.pos (mem_union_left _ hc') hd g (m.threshold p) hg m.x.pos hz
  refine ⟨f, fun q x => ?_⟩
  let v := q.R.vertex m.v
  have st : ∀ a ∈ (q.s.scene.cell v).stations, a.pos = m.x.pos ∨ a.pos ∈ m.B := by
    rw [q.here, ← q.inserts]
    exact List.forall_mem_cons.mpr ⟨.inl rfl, fun _ h => .inr (q.rest.mem_inserts h)⟩
  have pt : ∀ i ∈ (q.s.scene.cell v).ports, i.2 ∈ m.A := by
    rw [q.here, ← q.sites]
    exact fun i h => q.rest.seams_sub (q.rest.mem_seams h)
  have e (x : Stack q.X t q.s.hidden) : q.s.scene.value p.P x = ∑ i : m.choices p c.pos,
      f i * q.s.scene.observe p.P v (m.test p.P i.1.val (m.degree p c.pos i)) x :=
    contractGraph_replace _ _ v f _ (fun h hh => hf _ _ q.orderA q.orderB st pt x h (fun i _ => hh _))
  change traceStack t x q.s.hidden (q.s.scene.value p.P) = _
  rw [funext e, trace_sum]
  exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _

variable [Fintype F]

private theorem Job.next (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (hF : p.M * (2 * p.D + 1) < Fintype.card F) (hn : m.n < p.U)
    (safe : Covers m.a.ports m.v (p.U - m.n)) (rec : m.Subtasks p ν) : m.Solves p ν := by
  by_cases real : Nonempty (Task m p)
  swap
  · exact Job.vacuous (pow_pos (p.limit_pos F) _) hn.le real _
  obtain ⟨q⟩ := real
  obtain ⟨c, hc, hc'⟩ := q.collector
  obtain ⟨f, hf⟩ := Job.interpolate q d l hP c hc
  have solve (i : m.choices p c.pos) :
      m.Solvable p ν (m.evalAt p i.1.val (m.degree p c.pos i)) := by
    let z := i.1.val
    let j := m.degree p c.pos i
    have hi : i.2.val < orders m.seams c.pos (m.order p.P) p.g (m.threshold p) z := i.2.isLt
    change m.Solvable p ν (m.evalAt p z j)
    by_cases hs : z ∈ m.seams
    · have he : (m.threshold p : ℤ) ≤ -j := by
        conv at hi => rhs; rw [orders, ite_eq_left hs]
        dsimp only [j, z, degree] at *
        omega
      obtain ⟨G, hg, h'⟩ := Gate.of_cover safe hn hs
      rw [← hg]
      exact G.exit d l hP hF _ he q rec hn h'
    conv at hi => rhs; rw [orders, ite_eq_right hs]
    by_cases ht : z = c.pos
    · rw [ite_eq_left ht] at hi
      have he : j ≤ (p.g * m.threshold p : ℕ) := by dsimp only [j, z, degree] at *; omega
      rw [ht]
      exact Job.absorb q rec hn.le safe c hc d l hP j (by rw [ite_eq_left hc']; exact he)
    rw [ite_eq_right ht] at hi
    have he : j ≤ 0 := by dsimp only [j, z, degree] at *; omega
    have hz : z ∈ m.B := (mem_union.mp i.1.property).resolve_right hs
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [← heq]
    exact Job.absorb q rec hn.le safe u hu d l hP j (by split_ifs <;> omega)
  have fuel : 0 < m.fuel p := by
    have : 0 < p.U - m.n := by omega
    unfold Job.fuel
    positivity
  obtain ⟨z, hz, hb, h⟩ := Job.combine f _ solve fuel (q.choices_le c.pos)
  exact ⟨z, hz, hb, fun q => by change q.executes z (q.s.value p.P); rw [funext (hf q)]; exact h q⟩

theorem Record.run (a : Record F r t J L K N) (p l : ℕ) [ExpChar F p] (g H U M D : ℕ)
    (hF : M * (2 * D + 1) < Fintype.card F) (v : J) (z : F) (ν : ℕ → K) (safe : Covers a.ports v U) :
    ∃ q : Script F r t J L K N, q.Ordered ν 0 U ∧ q.Runs a (p ^ l) g H U M D v z ∧
      Fintype.card q.I ≤ breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) := by
  let P : Params := ⟨p ^ l, g, H, U, M, D⟩
  have go (m : Job F r t J L K N) (hn : m.n ≤ U) (hc : Covers m.a.ports m.v (U - m.n)) :
      m.Solves P ν := by
    induction h : m.fuel P using Nat.strong_induction_on generalizing m with
    | ind n ih =>
      by_cases he : m.n = U
      · exact Job.expire he
      apply Job.next p l rfl hF (lt_of_le_of_ne hn he) hc
      intro q he hn' safe'
      exact ih _ (he.trans_eq h) q hn' safe' rfl
  exact a.select (p := P) v z safe (fun m he h => go m (by omega) (by simpa [he] using h))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open scoped Classical
variable {F T V E X J L K N J' L' : Type} {r t : ℕ}
  (R : Reference J L N V E T X)

def Reference.region (vertex : J' ↪ V) (edge : L' ↪ E) : Reference J' L' N V E T X :=
  ⟨vertex, edge, R.name, R.key, R.ext, R.empty⟩

def Reference.world := R.region (.refl V) (.refl E)

variable {R} {R' : Reference J' L' N V E T X} {β : V ⊕ ℕ → K}
  {s : Stage F r t T V E X}

theorem Represents.change {u : s.St} {a : Entry F r t K N}
    (h : Represents R β s.hidden u a)
    (hk : R.key = R'.key) (hn : R.name = R'.name) (he : R.ext = R'.ext) :
    Represents R' β s.hidden u a :=
  ⟨h.pos, h.left, h.right, h.role, hn ▸ h.name, h.named, h.known, he ▸ hk ▸ h.label⟩

structure View (G : Record F r t V E K N) (f : J ↪ V) (g : L ↪ E)
    (a : Record F r t J L K N) : Prop where
  rows : ∀ i, G.rows (f i) = a.rows i
  ports : ∀ i, G.ports (f i) = (a.ports i).map (Prod.map g id)
  level : ∀ j, G.level (g j) = a.level j
  footprint : ∀ i, G.footprint (f i) = a.footprint i

variable {G : Record F r t V E K N} {a : Record F r t J L K N}

theorem Matches.view (h : Matches R'.world β s G)
    (v : View G R.vertex R.edge a)
    (hk : R'.key = R.key) (hn : R'.name = R.name) (he : R'.ext = R.ext) :
    Matches R β s a := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => h.known (R.vertex i)⟩
  · rw [← v.rows]
    exact (h.rows (R.vertex i)).imp fun u _ h => h.change (s := s) hk hn he
  · rw [← v.ports]
    have hc := h.ports (R.vertex i)
    change _ = (G.ports (R.vertex i)).map id at hc
    rwa [List.map_id] at hc
  · exact (h.level _).trans (v.level _)
  · exact (h.footprint _).trans (v.footprint _)

theorem View.unique {f : J ↪ V} {g : L ↪ E} {b : Record F r t J L K N}
    (h : View G f g a) (i : View G f g b) : a = b := by
  obtain ⟨ar, ap, al, af⟩ := a
  obtain ⟨br, bp, bl, bf⟩ := b
  congr 1
  · exact funext fun j => (h.rows j).symm.trans (i.rows j)
  · funext j
    exact (g.injective.prodMap Function.injective_id).list_map ((h.ports j).symm.trans (i.ports j))
  · exact funext fun j => (h.level j).symm.trans (i.level j)
  · exact funext fun j => (h.footprint j).symm.trans (i.footprint j)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical

structure Command (F : Type) [Field F] (r t : ℕ) (T V E X K N : Type)
    (P g H U M D : ℕ) (key : V → X → ℕ) where
  vertices : Type
  edges : Type
  ref : Reference vertices edges N V E T X
  shared : ref.key = key
  input : Record F r t vertices edges K N
  action : Script F r t vertices edges K N
  start : vertices
  pos : F
  runs : action.Runs input P g H U M D start pos

variable {F T V E X K N : Type} [Field F] {r t P g H U M D n : ℕ}
  {key : V → X → ℕ} {src dst : E → V}

def Command.target (c : (Command F r t T V E X K N P g H U M D key)) := (c.ref.vertex c.start, c.pos)

omit [Field F] in
theorem Outside.rekey {B : Set V} {A : Set E} {a b : (Stage F r t T V E X)} {β γ : V ⊕ ℕ → K}
    {add : List (K × ℕ)} {left right : V → X → ℕ}
    (h : Outside B A left a b β γ add) (he : left = right) : Outside B A right a b β γ add :=
  he ▸ h

namespace Wave

variable (C : Fin n → Command F r t T V E X K N P g H U M D key)

def vertices : Set V := {v | ∃ i, v ∈ Set.range (C i).ref.vertex}
def edges : Set E := {v | ∃ i, v ∈ Set.range (C i).ref.edge}

structure Separate : Prop where
  vertex : ∀ i j, i ≠ j → Disjoint (Set.range (C i).ref.vertex) (Set.range (C j).ref.vertex)
  edge : ∀ i j, i ≠ j → Disjoint (Set.range (C i).ref.edge) (Set.range (C j).ref.edge)

abbrev Index : Type := ∀ i, (C i).action.I

def fresh (a : Index C) := (List.ofFn fun i => (C i).action.fresh (a i)).flatten

def Execution : {n : ℕ} → (C : Fin n → (Command F r t T V E X K N P g H U M D key)) → Index C →
    (Stage F r t T V E X) → (Stage F r t T V E X) → (V ⊕ ℕ → K) → (V ⊕ ℕ → K) → Prop
  | 0, _, _, s, q, β, γ => s = q ∧ β = γ
  | _ + 1, C, a, s, q, β, γ =>
      ∃ p β', Update P g H U (C 0).ref β β' s p ((C 0).action.result (a 0))
          ((C 0).action.fresh (a 0)) ∧ Execution (Fin.tail C) (Fin.tail a) p q β' γ

structure Finish (s q : (Stage F r t T V E X)) (β γ : V ⊕ ℕ → K) (a : Index C) : Prop where
  history : Execution C a s q β γ
  reach : s.Reach P g H U q
  valid : q.Valid U
  calm : Calm q
  pending : Local.pending q ⊆ Local.pending s \ Set.range (Command.target ∘ C)
  outside : Outside (vertices C) (edges C) key s q β γ (fresh C a)
  result : ∀ i, Matches (C i).ref γ q ((C i).action.result (a i))

private theorem layout_of_reach {s q : (Stage F r t T V E X)} (h : s.Reach P g H U q) (hl : s.Layout src dst g) :
    q.Layout src dst g := by
  induction h with
  | refl => exact hl
  | tail _ step ih => exact step.layout ih

variable [Fintype V] [Fintype E]

theorem execute (h : Separate C) (s : (Stage F r t T V E X)) (β : V ⊕ ℕ → K)
    (hin : ∀ i, Matches (C i).ref β s (C i).input) (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : ∀ q, s.Reach P g H U q → q.Room M D) (hc : Calm s) :
    ∃ (q : Index C → (Stage F r t T V E X)) (γ : Index C → V ⊕ ℕ → K),
      (∀ a, Finish C s (q a) β (γ a) a) ∧
      ∀ x, s.value P x = ∑ a, (∏ i, (C i).action.weight (a i)) * (q a).value P x := by
  induction n generalizing s β with
  | zero =>
    refine ⟨fun _ => s, fun _ => β, fun a => ?_, by simp⟩
    refine ⟨⟨rfl, rfl⟩, .refl, hv, hc, by simp, ?_, fun i => i.elim0⟩
    simp only [fresh, List.ofFn_zero, List.flatten_nil]
    exact ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
      id, fun _ => rfl, fun _ _ _ => rfl, fun i _ => ((s.scene.cell i).pull_id).symm⟩
  | succ n ih =>
    let B := C 0
    let R := Fin.tail C
    obtain ⟨p, γ, hp, eq⟩ := B.runs B.ref β s src dst (hin 0) hl hv hr hc
    have hs : Separate R :=
      ⟨fun i j hn => h.vertex _ _ (Fin.succ_injective _ |>.ne hn),
        fun i j hn => h.edge _ _ (Fin.succ_injective _ |>.ne hn)⟩
    have he (j : B.action.I) (i : Fin n) : Matches (R i).ref (γ j) (p j) (R i).input := by
      have out := (hp j).1.outside.rekey (B.shared.trans (R i).shared.symm)
      apply (hin i.succ).outside out
      · exact fun v => Set.disjoint_left.mp (h.vertex i.succ 0 (Fin.succ_ne_zero _)) ⟨v, rfl⟩
      · exact fun e => Set.disjoint_left.mp (h.edge i.succ 0 (Fin.succ_ne_zero _)) ⟨e, rfl⟩
    have run (j : B.action.I) :=
      ih R hs (p j) (γ j) (he j) (layout_of_reach (hp j).1.reach hl) (hp j).1.valid
        (fun y hy => hr y ((hp j).1.reach.trans hy)) (hp j).2.1
    choose q δ hq hval using run
    refine ⟨fun a => q (a 0) (Fin.tail a), fun a => δ (a 0) (Fin.tail a), ?_, ?_⟩
    · intro a
      obtain ⟨h₁, _, pending₁⟩ := hp (a 0)
      have h₂ := hq (a 0) (Fin.tail a)
      refine ⟨⟨_, _, h₁, h₂.history⟩, h₁.reach.trans h₂.reach, h₂.valid, h₂.calm, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hx, hrest⟩ := h₂.pending hx
        obtain ⟨hx, hhead⟩ := pending₁ hx
        refine ⟨hx, ?_⟩
        rintro ⟨i, rfl⟩
        induction i using Fin.cases with
        | zero => exact hhead rfl
        | succ i => exact hrest ⟨i, rfl⟩
      · have a₁ := h₁.outside.mono (B' := vertices C) (A' := edges C)
          (fun _ h => ⟨0, h⟩) (fun _ h => ⟨0, h⟩)
        rw [B.shared] at a₁
        have a₂ := h₂.outside.mono (B' := vertices C) (A' := edges C)
          (fun _ ⟨i, h⟩ => ⟨i.succ, h⟩) (fun _ ⟨i, h⟩ => ⟨i.succ, h⟩)
        rw [fresh, List.ofFn_succ, List.flatten_cons]
        exact a₁.trans a₂
      · intro i
        induction i using Fin.cases with
        | zero =>
          have out := h₂.outside.rekey B.shared.symm
          apply h₁.match'.outside out
          · rintro v ⟨i, hi⟩
            exact Set.disjoint_left.mp (h.vertex i.succ 0 (Fin.succ_ne_zero _)) hi ⟨v, rfl⟩
          · rintro e ⟨i, hi⟩
            exact Set.disjoint_left.mp (h.edge i.succ 0 (Fin.succ_ne_zero _)) hi ⟨e, rfl⟩
        | succ i => exact h₂.result i
    · intro x
      rw [eq x, ← (Fin.consEquiv (fun i => (C i).action.I)).sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro j _
      rw [hval, mul_sum]
      apply sum_congr rfl
      intro l _
      simp only [show Fin.consEquiv (fun i => (C i).action.I) (j, l) = Fin.cons j l from rfl,
        Fin.prod_univ_succ, mul_assoc]
      rfl

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open scoped Classical
variable {F T V E X K N J L : Type} [Field F] {r t P g H U M D n : ℕ}
  {key : V → X → ℕ} {β γ : V ⊕ ℕ → K}
  {s q : Stage F r t T V E X} {R : Reference J L N V E T X} {a : Record F r t J L K N}
  {f : List (K × ℕ)} {B : Set V} {A : Set E}

def Known (s : Stage F r t T V E X) := ∀ v j, j ∈ s.footprint v → available s.hidden.length j

private theorem Update.known (h : Update P g H U R β γ s q a f) (hs : Known s) : Known q := by
  intro v j hj
  by_cases hv : v ∈ Set.range R.vertex
  · obtain ⟨i, rfl⟩ := hv
    exact h.match'.known i j hj
  · exact h.outside.known j (hs v j (by rwa [h.outside.footprint v hv] at hj))

def degree (ns : List ℕ) : V ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr i => (ns.reverse[i]?).getD 0

omit [Field F] in
theorem Outside.degree_old (h : Outside B A key s q β γ f) {j : V ⊕ ℕ}
    (hj : available s.hidden.length j) : degree q.hidden j = degree s.hidden j := by
  cases j with
  | inl => rfl
  | inr i =>
    change i < s.hidden.length at hj
    simp only [degree, h.history, List.reverse_append, List.reverse_reverse]
    rw [List.getElem?_append_left (by simpa using hj)]

omit [Field F] in
private theorem Outside.degree_new (h : Outside B A key s q β γ f) (i : Fin f.length) :
    degree q.hidden (.inr (s.hidden.length + i.val) : V ⊕ ℕ) = (f.get i).2 := by
  simp only [degree, h.history, List.reverse_append, List.reverse_reverse]
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem Update.fresh {j : V ⊕ ℕ} (h : Update P g H U R β γ s q a f)
    (hold : ¬ available s.hidden.length j) (hnew : available q.hidden.length j) :
    ∃ i : Fin f.length, j = .inr (s.hidden.length + i.val) ∧
      (γ j, degree q.hidden j) = f.get i := by
  cases j with
  | inl => exact (hold trivial).elim
  | inr j =>
    simp only [available, h.outside.length] at hold hnew
    let i : Fin f.length := ⟨j - s.hidden.length, by omega⟩
    have hi : j = s.hidden.length + i.val := by dsimp [i]; omega
    refine ⟨i, congrArg _ hi, ?_⟩
    rw [hi, h.outside.new, h.outside.degree_new]

namespace Wave

variable {C : Fin n → Command F r t T V E X K N P g H U M D key} {a : Index C}

def Together (C : Fin n → Command F r t T V E X K N P g H U M D key) (v w : V) :=
  v = w ∨ ∃ i, v ∈ Set.range (C i).ref.vertex ∧ w ∈ Set.range (C i).ref.vertex

def Origins (C : Fin n → Command F r t T V E X K N P g H U M D key) (a : Index C)
    (s q : Stage F r t T V E X) (β γ : V ⊕ ℕ → K) : Prop :=
  ∃ offset : Fin n → ℕ, ∀ v j, j ∈ q.footprint v →
    (∃ w, Together C v w ∧ j ∈ s.footprint w ∧ γ j = β j ∧ degree q.hidden j = degree s.hidden j) ∨
    ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ k : Fin ((C i).action.fresh (a i)).length,
      j = .inr (offset i + k.val) ∧ (γ j, degree q.hidden j) = ((C i).action.fresh (a i)).get k

theorem Execution.origins {keys : V → X → X → Prop} {ext : T → X → X → Prop}
    (h : Execution C a s q β γ) (sep : Separate C) (ctrl : s.Controls keys ext)
    (known : Known s) : Origins C a s q β γ := by
  induction n generalizing s β with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Fin.elim0, fun v j hj => .inl ⟨v, .inl rfl, hj, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨p, δ, head, tail⟩ := h
    have sep' : Separate (Fin.tail C) :=
      ⟨fun i j hn => sep.vertex _ _ ((Fin.succ_injective _).ne hn),
        fun i j hn => sep.edge _ _ ((Fin.succ_injective _).ne hn)⟩
    obtain ⟨offset, h₁⟩ := ih tail sep' (head.reach.controls ctrl) (head.known known)
    refine ⟨Fin.cons s.hidden.length offset, fun v j hj => ?_⟩
    rcases h₁ v j hj with ⟨w, hvw, hw, hγ, he⟩|⟨i, hv, k, hj, hγ⟩
    · rcases hvw with rfl|⟨i, hv, hw'⟩
      · rcases head.outside.origin head.reach ctrl known hw with ⟨w, hv, hj⟩|⟨hv, hj⟩
        · have ho := known w _ hj
          refine .inl ⟨w, ?_, hj, hγ.trans (head.outside.old _ ho), he.trans (head.outside.degree_old ho)⟩
          exact hv.imp_right (fun h => ⟨0, h⟩)
        · obtain ⟨k, hk, heq⟩ := head.fresh hj (head.known known _ _ hw)
          refine .inr ⟨0, hv, k, ?_, ?_⟩
          · simpa only [Fin.cons_zero] using hk
          · rw [hγ, he]; exact heq
      · have out := Set.disjoint_left.mp (sep.vertex i.succ 0 (Fin.succ_ne_zero i)) hw'
        rw [head.outside.footprint w out] at hw
        have ho := known w _ hw
        exact .inl ⟨w, .inr ⟨i.succ, hv, hw'⟩, hw, hγ.trans (head.outside.old _ ho),
          he.trans (head.outside.degree_old ho)⟩
    · exact .inr ⟨i.succ, hv, k, by simpa only [Fin.cons_succ] using hj, hγ⟩

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open scoped Classical
variable {F T V E X K N : Type} {r t P g H U M D n Q W : ℕ}

abbrev Stamp (Q W U : ℕ) := Fin Q × Option (Fin W × Fin (U + 1))

def created (color : V → Fin Q) (i : Fin W) (v : V) (k : ℕ) : Stamp Q W U :=
  (color v, some (i, ⟨min k U, by omega⟩))

def earlier (n : ℕ) (a : Stamp Q W U) : Prop :=
  ∀ i, a.2 = some i → i.1.val < n

theorem earlier.created (color : V → Fin Q) (i : Fin W) (v : V) (k : ℕ) :
    earlier (i.val + 1) (Local.created (U := U) color i v k) := by
  rintro _ h
  cases Option.some.inj h
  exact Nat.lt_succ_self _

theorem earlier.ne_created (color : V → Fin Q) (i : Fin W) {s : Stamp Q W U}
    (h : earlier i.val s) (v : V) (k : ℕ) : s ≠ Local.created color i v k := by
  rintro rfl
  exact Nat.lt_irrefl _ (h _ rfl)

def Distinct (near : V → V → Prop) (s : Stage F r t T V E X) (β : V ⊕ ℕ → K) : Prop :=
  ∀ v w, near v w → ∀ j ∈ s.footprint v, ∀ k ∈ s.footprint w, β j = β k → j = k

structure Clean (near : V → V → Prop) (s : Stage F r t T V E X)
    (β : V ⊕ ℕ → Stamp Q W U) (i : ℕ) : Prop where
  distinct : Distinct near s β
  old : ∀ v j, j ∈ s.footprint v → earlier i (β j)

namespace Wave
variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key} {a : Index C}

theorem Origins.clean (h : Origins C a s q β γ)
    {outer inner : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean outer s β wave.val)
    (unique : ∀ v w, outer v w → color v = color w → v = w)
    (room : ∀ v w v' w', inner v w → Together C v v' → Together C w w' → outer v' w')
    (root : Fin n ↪ V) (home : ∀ i, root i ∈ Set.range (C i).ref.vertex)
    (fresh : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U) :
    Clean inner q γ (wave.val + 1) := by
  obtain ⟨o, ho⟩ := h
  have from_key (v j) (hj : j ∈ q.footprint v) :
      (∃ w, Together C v w ∧ j ∈ s.footprint w ∧ γ j = β j) ∨
      ∃ i k, Together C v (root i) ∧ k < U ∧ j = .inr (o i + k) ∧
        γ j = created color wave (root i) k := by
    rcases ho v j hj with ⟨w, hw, hm, hg, _⟩ | ⟨i, hi, k, hk, hg⟩
    · exact .inl ⟨w, hw, hm, hg⟩
    · obtain ⟨hb, he⟩ := fresh i (a i)
      simp only [zero_add] at hb he
      exact .inr ⟨i, k.val, .inr ⟨i, hi, home i⟩, k.isLt.trans_le hb, hk,
        (congrArg Prod.fst hg).trans (he k)⟩
  constructor
  · intro v w hw j hj k hk he
    rcases from_key v j hj with ⟨a, ha, hb, hc⟩ | ⟨i, l, ha, hb, hi, hc⟩ <;>
      rcases from_key w k hk with ⟨b, ha', hb', hc'⟩ | ⟨i', l', ha', hb', hi', hc'⟩
    · exact old.distinct _ _ (room _ _ _ _ hw ha ha') _ hb _ hb' (hc.symm.trans (he.trans hc'))
    · exact (earlier.ne_created color wave (old.old _ _ hb) _ _ (hc.symm.trans (he.trans hc'))).elim
    · exact (earlier.ne_created color wave (old.old _ _ hb') _ _ (hc'.symm.trans (he.symm.trans hc))).elim
    · have e := hc.symm.trans (he.trans hc')
      have root_eq := unique _ _ (room _ _ _ _ hw ha ha') (congrArg Prod.fst e)
      have eq := root.injective root_eq
      have hval := congrArg (fun x => x.2.val) (Option.some.inj (congrArg Prod.snd e))
      change min l U = min l' U at hval
      rw [min_eq_left hb.le, min_eq_left hb'.le] at hval
      rw [hi, hi', eq, hval]
  · intro v j hj
    rcases from_key v j hj with ⟨w, _, hm, hg⟩ | ⟨i, k, _, _, _, hg⟩
    · rw [hg]
      exact fun _ he => Nat.lt_succ_of_lt (old.old _ _ hm _ he)
    · rw [hg]
      exact earlier.created _ _ _ _

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Wave

open scoped Classical
variable {I V A : Type} {J : I → Type}

def write (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A) : V → A :=
  Function.extend (fun t : Σ i, J i => addr t.1 t.2) (fun t => data t.1 t.2) old

theorem write_at (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A)
    (h : ∀ i j, i ≠ j → Disjoint (Set.range (addr i)) (Set.range (addr j)))
    (i : I) (v : J i) : write addr old data (addr i v) = data i v := by
  have hinj : Function.Injective (fun t : Σ i, J i => addr t.1 t.2) := by
    rintro ⟨i, v⟩ ⟨j, w⟩ eq
    have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (h i j hn) ⟨v, rfl⟩ ⟨w, eq.symm⟩
    subst j
    rw [show v = w from (addr i).injective eq]
  exact hinj.extend_apply _ _ ⟨i, v⟩

theorem write_away (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A)
    (v : V) (h : ¬ ∃ i, v ∈ Set.range (addr i)) : write addr old data v = old v := by
  apply Function.extend_apply'
  rintro ⟨⟨i, j⟩, e⟩
  exact h ⟨i, j, e⟩

variable {F T E X K N : Type} [Field F] {r t P g H U M D n : ℕ} {key : V → X → ℕ}
  (C : Fin n → Command F r t T V E X K N P g H U M D key)
  (G : Record F r t V E K N)

def update (i : Index C) : Record F r t V E K N where
  rows := write (fun j => (C j).ref.vertex) G.rows (fun j => ((C j).action.result (i j)).rows)
  ports := G.ports
  level := write (fun j => (C j).ref.edge) G.level (fun j => ((C j).action.result (i j)).level)
  footprint := write (fun j => (C j).ref.vertex) G.footprint
    (fun j => ((C j).action.result (i j)).footprint)

variable {J' L' : Type} (R : Reference J' L' N V E T X)

structure Prepared : Prop where
  separate : Separate C
  key_eq : R.key = key
  name_eq : ∀ i, (C i).ref.name = R.name
  ext_eq : ∀ i, (C i).ref.ext = R.ext
  views : ∀ i, View G (C i).ref.vertex (C i).ref.edge (C i).input

variable {C G R} {s q : Stage F r t T V E X} {β γ : V ⊕ ℕ → K} {a : Index C}

theorem Prepared.inputs (h : Prepared C G R) (e : Matches R.world β s G) :
    ∀ i, Matches (C i).ref β s (C i).input :=
  fun i => e.view (h.views i) (h.key_eq.trans (C i).shared.symm) (h.name_eq i).symm (h.ext_eq i).symm

theorem Prepared.outputs (h : Prepared C G R) (e : Matches R.world β s G)
    (done : Finish C s q β γ a) : Matches R.world γ q (update C G a) := by
  have out := done.outside.rekey h.key_eq.symm
  obtain ⟨π, hb, hk, hw⟩ := out.project
  have vertex (v : V) :
      List.Forall₂ (Represents R.world γ q.hidden) (q.scene.cell v).stations ((update C G a).rows v) ∧
      (q.footprint v).image γ = (update C G a).footprint v ∧
      ∀ j ∈ q.footprint v, available q.hidden.length j := by
    by_cases hv : v ∈ vertices C
    · obtain ⟨i, j, rfl⟩ := hv
      unfold update
      simp only [write_at _ _ _ h.separate.vertex i j]
      refine ⟨?_, (done.result i).footprint j, (done.result i).known j⟩
      exact ((done.result i).rows j).imp fun _ _ hx =>
        hx.change (s := q) ((C i).shared.trans h.key_eq.symm) (h.name_eq i) (h.ext_eq i)
    · unfold update
      simp only [write_away _ _ _ v hv]
      rw [hw v hv, out.footprint v hv]
      refine ⟨?_, ?_, fun j hj => out.known j (e.known v j hj)⟩
      · change List.Forall₂ _ (List.map _ _) _
        rw [List.forall₂_map_left_iff]
        exact (e.rows v).imp (fun _ _ h' => Represents.project (R := R.world) out π hb hk h')
      · rw [← e.footprint]
        exact Finset.image_congr fun j hj => out.old j (e.known v j hj)
  refine ⟨fun v => (vertex v).1, ?_, ?_, fun v => (vertex v).2.1, fun v => (vertex v).2.2⟩
  · intro v
    exact (congrFun done.reach.ports_eq v).trans (e.ports v)
  · intro j
    change q.scene.level j = (update C G a).level j
    simp only [update]
    by_cases hj : j ∈ edges C
    · obtain ⟨i, k, rfl⟩ := hj
      rw [write_at _ _ _ h.separate.edge i k]
      exact (done.result i).level k
    · rw [write_away _ _ _ j hj, out.level j hj]
      exact e.level j

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Wave
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Sphere Routing.Private Finset
open scoped Classical
variable {F K T E X : Type} [Field F] [Field K] [Algebra K F] {ℓ D g b d m : ℕ}

abbrev Pattern (K : Type) (D g n : ℕ) :=
  Σ s : Fin (100 * D + 1), Σ p : Fin (2 * g + 1),
    Σ w : {u : Fin (s.val + p.val) → Fin (n + 1) // (∑ i, 4 * (u i).val) ≤ n},
      Plant.Bits (fun i => (w.val i).val) → K

def Pattern.template (p : Pattern K D g (probes ℓ D)) (F : Type) [Field F] (r : ℕ) :
    Template K F Unit Unit Unit r where
  stations := p.1.val
  ports := p.2.1.val
  label _ := ()
  seam _ := ()
  width i := (p.2.2.1.val i).val
  weight _ _ _ := 0
  rule := p.2.2.2

def Pattern.patch (p : Pattern K D g (probes ℓ D)) (h : Ready K ℓ D g m b d) :
    (p.template F (d * b)).Patch m (probes ℓ D) (rate ℓ D) :=
  (h F _ _ _ inferInstance inferInstance _ p.2.2.1.2
    (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.1.isLt)).some

def pattern (u : Template K F T E X (d * b)) (hw : (∑ i, 4 * u.width i) ≤ probes ℓ D)
    (hs : u.stations ≤ 100 * D) (hp : u.ports ≤ 2 * g) : Pattern K D g (probes ℓ D) :=
  ⟨⟨_, Nat.lt_succ_of_le hs⟩, ⟨_, Nat.lt_succ_of_le hp⟩, ⟨fun i => ⟨u.width i, by
    have := (single_le_sum (fun j _ => Nat.zero_le (4 * u.width j)) (mem_univ i)).trans hw
    omega⟩, hw⟩, u.rule⟩

def canonical (h : Ready K ℓ D g m b d) (u : Template K F T E X (d * b))
    (hw : (∑ i, 4 * u.width i) ≤ probes ℓ D) (hs : u.stations ≤ 100 * D) (hp : u.ports ≤ 2 * g) :
    u.Patch m (probes ℓ D) (rate ℓ D) :=
  let v := (pattern u hw hs hp).patch (F := F) h
  ⟨v.pos, v.program, v.small, v.sound⟩

variable [Fintype K] (F)

def pool (h : Ready K ℓ D g m b d) : Finset (Program F (probes ℓ D) b d) :=
  univ.image (fun i : Pattern K D g (probes ℓ D) => (i.patch (F := F) h).program)

theorem pool_bound (h : Ready K ℓ D g m b d) :
    (pool F h).card ≤ Fintype.card (Pattern K D g (probes ℓ D)) := card_image_le

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

open Classical Coloring Transcript

variable {H v K m d ℓ u : ℕ} {D Z X : Type}

def anchored (e : Fin H ↪ Anchor v K) (src : Fin H → D → Bool)
    (i : Fin K) (p : BinKey v D) : Bool :=
  p.2.elim (decide ((i, p.1) ∈ Set.range e))
    (fun k => Function.extend e (fun j => src j k) (fun _ => false) (i, p.1))

theorem BinData.anchored {code : (D → Bool) → Descriptor m d ℓ} {l : Inventory H m d}
    (hv : 0 < v) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)
    {ix : Index l u} {f : Label H m ℓ} {src : Fin H → D → Bool}
    (hlen : ∀ i, (code (src i)).len = l i) (hf : ∀ i, (code (src i)).label = f i)
    (hi : ∀ i j p (k : Fin (l i j p)), (code (src i)).slot j p k.val = (ix i j ⟨p, k⟩).val) :
    BinData code l u v K hv hs hk ix f src (PackRows.anchored (anchor l u v K hv hs hk) src) :=
  ⟨fun _ _ => decide_eq_true_iff,
    fun i k => (anchor l u v K hv hs hk).injective.extend_apply (fun j => src j k) (fun _ => false) i, hlen, hf, hi⟩

variable [Fintype X] [Fintype D] [Fintype Z] {w j h r cap : ℕ}

theorem bin_service (F : Type) [Field F] (len : (D → Bool) → ℕ)
    (code : (D → Bool) → Descriptor m d ℓ) (user : (D → Bool) → Fin d → Fin (2 ^ r) → Z → Bool)
    (src : B h → D → X ⊕ Bool) (dst : Fin K → BinOut (2 ^ r) u m ℓ Z → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hsize : 2 ^ h + K * 2 ^ r ≤ 2 ^ j)
    (hkey : Fintype.card (BinKey (2 ^ r) D) + Fintype.card (BinOut (2 ^ r) u m ℓ Z) < j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 12 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let t := anchored (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) (fun i => Sum.elim x id ∘ src i)
        f x = if ∀ i, Sum.elim x id ∘ dst i = binFunction u code user (t i) then 1 else 0 := by
  let Y := Fin K × BinKey (2 ^ r) D
  let O := Fin K × BinOut (2 ^ r) u m ℓ Z
  let get (i : Anchor (2 ^ r) K) (k : D) : (X ⊕ Y) ⊕ Bool := .inl (.inr (i.1, i.2, some k))
  let used (i : Anchor (2 ^ r) K) : (X ⊕ Y) ⊕ Bool := .inl (.inr (i.1, i.2, none))
  obtain ⟨t, ht, ht'⟩ := anchor_scatter (m := m) (d := d) (u := u) F len
    (fun i => liftTap ∘ src i) get used hj hj' hc ha hd hsize
  have hK : K ≤ 2 ^ j := (Nat.le_mul_of_pos_right K (Nat.two_pow_pos r)).trans
    ((Nat.le_add_left _ _).trans hsize)
  have hcap : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj')) (by omega)) ha
  let input (i : Fin K) (k : BinKey (2 ^ r) D) : Y ⊕ Bool := .inl (i, k)
  let tap : Y ⊕ O → (X ⊕ Y) ⊕ Bool := Sum.elim (fun y => .inl (.inr y)) (fun o => liftTap (dst o.1 o.2))
  have hnet := binTransform F code user input (Equiv.refl O) hj hj' hc hcap hkey hK
  obtain ⟨f, hf, hout⟩ := hide_unique hc ht (precompute hc ((tap_depends tap).bnet F) hnet)
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · have hy : Fintype.card Y + Fintype.card O ≤ 2 ^ j * (2 * w) := by
      rw [show Fintype.card Y = K * Fintype.card (BinKey (2 ^ r) D) by
        rw [Fintype.card_prod, Fintype.card_fin],
        show Fintype.card O = K * Fintype.card (BinOut (2 ^ r) u m ℓ Z) by
          rw [Fintype.card_prod, Fintype.card_fin], ← mul_add]
      exact Nat.mul_le_mul hK (hkey.le.trans (by omega))
    intro a i
    obtain ⟨q, hq, hn⟩ := hf a i
    refine ⟨q, hq.trans ?_, hn⟩
    have hh := Nat.mul_le_mul_left (2 ^ j) (show j ≤ 2 * w by omega)
    simp only [Fintype.card_sum, Install.localCost]
    ring_nf at hy hh ⊢
    omega
  let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let val := anchored e (fun i => Sum.elim x id ∘ src i)
  let y : Y → Bool := Function.uncurry val
  have unique (z : Y → Bool) : t (Sum.elim x z) = if y = z then 1 else 0 := by
    rw [ht' _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [get, used, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, read_lift]
    congr 1
    apply propext
    constructor
    · rintro ⟨on, data⟩
      funext ⟨i, k, q⟩
      cases q with
      | none => exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (on (i, k)).symm)
      | some j => exact (data (i, k) j).symm
    · rintro rfl
      exact ⟨fun _ => decide_eq_true_iff, fun _ _ => rfl⟩
  rw [hout x y unique]
  simp only [Function.comp_apply]
  congr 1
  apply propext
  simp only [funext_iff, applyRows, tap, input,
    Sum.elim_inl, Sum.elim_inr, Function.comp_def, read_lift]
  exact ⟨fun h i k => (h (i, k)).symm, fun h p => (h p.1 p.2).symm⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows.Channels
open Classical Coloring Install Transcript

variable {h r n : ℕ}

abbrev Short (r : ℕ) := slots (word (r + 2))
abbrev Long (h : ℕ) := slots (word h) ⊕ slots (word h)

def short : Option (Bool × B r) → Short r → Bool
  | none => fun _ => false
  | some (b, i) => Sum.elim (fun _ => true) (Sum.elim (fun _ => b) ((Format.addr r).code i))

def long (x : B h × B h) : Long h → Bool := (Format.pair (.addr h) (.addr h)).code x

private abbrev Fields (h r : ℕ) := Long h ⊕ slots (word r)

variable (hn : 2 * h + r ≤ n)

private def placeBits : Fields h r ↪ slots (word n) :=
  (Function.Embedding.nonempty_of_card_le (show Fintype.card (Fields h r) ≤ Fintype.card (slots (word n))
    by simpa [Fields, Long, two_mul] using hn)).some

private def takeBit (i : slots (word n)) : Option (Fields h r) :=
  if hit : ∃ j, placeBits hn j = i then some hit.choose else none

private theorem take_place (j : Fields h r) : takeBit hn (placeBits hn j) = some j := by
  have h : ∃ i, placeBits hn i = placeBits hn j := ⟨j, rfl⟩
  rw [takeBit, dite_eq_left h, (placeBits hn).injective h.choose_spec]

private def write (x : Long h → Bool) (y : slots (word r) → Bool) (j : slots (word n)) :=
  (takeBit hn j).elim false (Sum.elim x y)

def code : (B h × B h × B r) ↪ Val (word n) where
  toFun x := (bits (word n)).symm (write hn (long (x.1, x.2.1)) ((Format.addr r).code x.2.2))
  inj' := by
    rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ eq
    have he := (bits (word n)).symm.injective eq
    have hx : (i, j) = (i', j') := by
      apply (Format.pair (.addr h) (.addr h)).code.injective
      funext t
      simpa only [write, take_place, Option.elim_some, Sum.elim_inl, long] using
        congrFun he (placeBits hn (.inl t))
    have hy : k = k' := by
      apply (Format.addr r).code.injective
      funext t
      simpa only [write, take_place, Option.elim_some, Sum.elim_inr] using
        congrFun he (placeBits hn (.inr t))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    rw [hy]

def merge (x : Long h → Bool) (y : Short r → Bool) : Short n → Bool :=
  if y (.inl ()) then Sum.elim (fun _ => true)
    (Sum.elim (fun _ => y (.inr (.inl ()))) (write hn x (fun i => y (.inr (.inr i)))))
  else bits (word (n + 2)) (false, false, Lookup.zero n)

theorem merge_none (x : Long h → Bool) :
    merge hn x (short none) = bits (word (n + 2)) (false, false, Lookup.zero n) := rfl

theorem merge_eq (x : B h × B h) (y : Option (Bool × B r)) :
    merge hn (long x) (short y) = bits (word (n + 2)) (fill (code hn) x y) := by
  cases y with
  | none => rfl
  | some s =>
    obtain ⟨b, k⟩ := s
    funext t
    rcases t with _|_|i
    · rfl
    · rfl
    · exact congrFun ((bits (word n)).apply_symm_apply (write hn (long x) ((Format.addr r).code k))).symm i

private theorem merge_bit (i : Short n) :
    ∃ j : Long h ⊕ Short r, ∀ a b c d, b (.inl ()) = d (.inl ()) →
      Sum.elim a b j = Sum.elim c d j → merge hn a b i = merge hn c d i := by
  rcases i with _ | _ | k
  · refine ⟨.inr (.inl ()), fun a b c d he _ => ?_⟩
    simp only [merge, he, ite_apply, Sum.elim_inl]
  · refine ⟨.inr (.inr (.inl ())), fun a b c d he hf => ?_⟩
    change b _ = d _ at hf
    simp only [merge, he, ite_apply, Sum.elim_inr, Sum.elim_inl, hf]
  · cases hk : takeBit hn k with
    | none =>
      refine ⟨.inr (.inl ()), fun a b c d he _ => ?_⟩
      simp only [merge, he, ite_apply, Sum.elim_inr, write, hk, Option.elim_none]
    | some j =>
      refine ⟨Sum.map id (fun v => .inr (.inr v)) j, fun a b c d he hf => ?_⟩
      simp only [merge, he, ite_apply, Sum.elim_inr, write, hk, Option.elim_some]
      cases j <;> simp_all

variable {F I X : Type} [Field F] [Fintype I] [Fintype X]
    (lg : I → Long h → X ⊕ Bool) (sm : I → Short r → X ⊕ Bool) (out : I → Short n → X ⊕ Bool)

def written (x : X → Bool) : Prop :=
  ∀ i, Sum.elim x id ∘ out i = merge hn (Sum.elim x id ∘ lg i) (Sum.elim x id ∘ sm i)

theorem merge_net : Weight F (fun x => if written hn lg sm out x then 1 else 0)
    (Fintype.card X + 136 * (Fintype.card I * (n + 2)) + 17) := by
  let bad (x : X → Bool) (p : I × Short n) :=
    decide (Sum.elim x id (out p.1 p.2) ≠ merge hn (Sum.elim x id ∘ lg p.1) (Sum.elim x id ∘ sm p.1) p.2)
  have hb : Depends bad 3 := by
    rintro ⟨i, j⟩
    obtain ⟨k, hk⟩ := merge_bit hn j
    obtain ⟨A, ha, h₁⟩ := tap_depends (sm i) (.inl ())
    obtain ⟨B, hb, h₂⟩ := tap_depends (Sum.elim (lg i) (sm i)) k
    obtain ⟨D, hd, h₃⟩ := tap_depends (out i) j
    refine ⟨(A ∪ B) ∪ D, ?_, fun x y he => ?_⟩
    · have := Finset.card_union_le A B
      have := Finset.card_union_le (A ∪ B) D
      omega
    have h₁ := h₁ x y (fun _ h => he _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have h₂ := h₂ x y (fun _ h => he _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have h₃ := h₃ x y (fun _ h => he _ (Finset.mem_union_right _ h))
    have eq : merge hn (Sum.elim x id ∘ lg i) (Sum.elim x id ∘ sm i) j =
        merge hn (Sum.elim y id ∘ lg i) (Sum.elim y id ∘ sm i) j :=
      hk _ _ _ _ h₁ (by cases k <;> exact h₂)
    simp only [Function.comp_apply] at h₃
    simp only [bad, eq, h₃]
  have net := ((hb.bnet F).comp (BNet.any F (I × Short n))).weight
    (Weight.dense F Unit (fun x => if x () then 0 else 1))
  convert net using 1
  · funext x
    have eq : (∃ i, bad x i = true) ↔ ¬written hn lg sm out x := by
      simp only [bad, written, Prod.exists, funext_iff, decide_eq_true_eq, not_forall, Function.comp_apply]
    simp only [Function.comp_apply, decide_eq_true_eq, eq, ite_not]
  · simp only [localCost, Fintype.card_prod, Fintype.card_unit, Short]
    rw [card_slots (word (n + 2)), wd_word]
    omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows.Channels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Classical Transcript Coloring

variable {X Y D L T P : Type} {h r K d u j w m n cap : ℕ}

def readIndex (r : ℕ) : RelayRead (Fin (2 * 2 ^ r) × Fin (2 * 2 ^ r)) r :=
  fun c i => if he : ∃ j, c (i, j) = true then some he.choose else none

theorem readIndex_eq {c : Fin (2 * 2 ^ r) × Fin (2 * 2 ^ r) → Bool} {i j : Fin (2 * 2 ^ r)}
    (hc : ∀ k, c (i, k) = true ↔ k = j) : readIndex r c i = some j := by
  have he : ∃ k, c (i, k) = true := ⟨j, (hc j).mpr rfl⟩
  rw [readIndex, dite_eq_left he, (hc _).mp he.choose_spec]

theorem delivered_at {Z : Type} (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (v : Address (2 ^ r) K) (i : B h × Fin d)
    (hb : v.1 = (e i).1) (hr : read (Sum.elim x id ∘ ctrl v.1) v.2 = some (e i).2) :
    delivered e srcLong read ctrl x v = Sum.elim x id ∘ srcLong i := by
  funext t
  rw [delivered, hr, Option.elim_some, hb, Prod.mk.eta, e.injective.extend_apply]
  rfl

private theorem delivered_lift {Z : Type} (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (y : Y → Bool) (v : Address (2 ^ r) K) :
    delivered e (fun i => liftTap ∘ srcLong i) read (fun i => liftTap ∘ ctrl i) (Sum.elim x y) v =
      delivered e srcLong read ctrl x v := by
  funext k
  simp only [delivered, read_lift_fun, Function.comp_apply, read_lift]

namespace Channels

private theorem cost {X Y T N w : ℕ} (hp : 0 < N) (hy : Y ≤ N * (4 * w)) (ht : T ≤ N * (4 * w)) :
    8 * (X + Y) + 9 * (10 ^ 12 * (X + Y + N * (1 + w)) + 4 * (X + Y + 136 * T + 17)) ≤ 10 ^ 15 * (X + N * (1 + w)) := by
  ring_nf at *
  omega

theorem header_net (F : Type) [Field F] [Fintype X] [Fintype D] [Fintype L] [Fintype T] [Fintype P]
    (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool) (srcLong : B h × Fin d → Long h → X ⊕ Bool)
    (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (sm : Address (2 ^ r) K → Short r → X ⊕ Bool) (out : Address (2 ^ r) K → Short n → X ⊕ Bool)
    (hcode : 2 * h + r ≤ n) (hout : n + 2 ≤ 4 * w) (layout : Long h ↪ T × P)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + 2 * h + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d)
    (hz : Fintype.card L + 2 * ((2 * 2 ^ r) * Fintype.card P) < j) (ht : K * Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 15 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        f x = if ∀ v, Sum.elim x id ∘ out v =
          merge hcode (delivered (portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) srcLong read ctrl x v)
            (Sum.elim x id ∘ sm v) then 1 else 0 := by
  let A := Address (2 ^ r) K
  let Y := A × Long h
  let get (a : A) (k : Long h) : (X ⊕ Y) ⊕ Bool := .inl (.inr (a, k))
  have hw : Fintype.card (Long h) = 2 * h := by simp [Long, two_mul]
  obtain ⟨t, ht₁, ht₂⟩ := port_relay (m := m) (u := u) F len (fun i => liftTap ∘ src i)
    (fun i => liftTap ∘ srcLong i) read (fun i => liftTap ∘ ctrl i) get layout hj hj' hc ha hd
    (by rwa [hw]) hsize hdpos hz ht
  have hnet := merge_net (F := F) hcode get (fun i => liftTap ∘ sm i) (fun i => liftTap ∘ out i)
  obtain ⟨f, hf, he⟩ := hide_unique hc ht₁ (of_weight hc hnet)
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · intro a i
    obtain ⟨v, hv, net⟩ := hf a i
    refine ⟨v, hv.trans ?_, net⟩
    have hi : Fintype.card A ≤ 2 ^ j := by simp only [A, Address, Fintype.card_prod, Fintype.card_fin]; omega
    have hh : Fintype.card Y ≤ 2 ^ j * (4 * w) := by
      rw [show Fintype.card Y = Fintype.card A * Fintype.card (Long h) from Fintype.card_prod .., hw]
      exact Nat.mul_le_mul hi (by omega)
    rw [Fintype.card_sum]
    exact cost (Nat.two_pow_pos j) hh (Nat.mul_le_mul hi hout)
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let values : Y → Bool := Function.uncurry (delivered e srcLong read ctrl x)
  have unique (y : Y → Bool) : t (Sum.elim x y) = if values = y then 1 else 0 := by
    rw [ht₂ _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [delivered_lift]
    congr 1
    exact propext ⟨fun h => funext fun ⟨i, j⟩ => (congrFun (h i) j).symm, by rintro rfl i; rfl⟩
  rw [he x values unique]
  simp only [written, read_lift_fun]
  rfl

end Channels
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Packing PackRows Coloring Assembly

structure Dimensions where

  h : ℕ

  b : ℕ

  q : ℕ

  u : ℕ

  r : ℕ

  p : ℕ

  K : ℕ

  d : ℕ

  n : ℕ

  a : ℕ
  e : ℕ
  width : q * b = 2 * u
  cover : n * q = 2 * 2 ^ h
  bpos : 0 < b
  qpos : 0 < q
  ppos : 0 < p

namespace Dimensions
variable (D : Dimensions) {F : Type} (S : Scheme F)

abbrev v := 2 ^ D.r
abbrev z := bundleSize D.v D.p
abbrev Addr := PackRows.Address D.v D.K
abbrev PortCount := 2 * 2 ^ S.d + D.d

abbrev StackBits := Fin D.b × Fin D.z
abbrev Label := Fin D.d × Cell D.h × Fin D.b
abbrev Source := Fin D.u → Option D.Label

abbrev ExteriorBits := Unit ⊕ (Fin D.q × Option (Fin D.h))
abbrev User := Channels.Short D.r ⊕ D.ExteriorBits
abbrev Names := Fin D.e
abbrev BinOutput := BinOut D.v D.u (2 ^ S.h) S.ℓ D.User
abbrev Decisions := (Fin D.K × D.BinOutput S) ⊕ (D.Addr × (Channels.Short D.a ⊕ D.Names))
abbrev Originals (x y : Wire) := (Stack.Outer x y × Cell D.h) × D.StackBits

theorem upos : 0 < D.u := by
  have h := D.width
  have := Nat.mul_pos D.qpos D.bpos
  omega

theorem zpos : 0 < D.z := Nat.mul_pos (by positivity) D.ppos

def cellCode : Cell D.h ↪ (Fin D.h → Bool) :=
  (Fintype.equivOfCardEq (by simp [Cell])).toEmbedding

end Dimensions
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Coloring PackRows Classical

variable {F : Type} [Field F] {x y : Wire}

abbrev Dimensions.copies (D : Dimensions) := 2 ^ D.h * (D.b * D.z)

structure Assignment (D : Dimensions) (S : Scheme F) (G : Diagram F x y) where
  depth : ℕ
  state : Packing.HostNet F (Stack.fringe (copies x D.copies) (copies y D.copies)) depth D.z
  rows : S.format.obj
  post : S.Posting rows state
  capacity : ℕ
  holders : Stack.Holders G state capacity
  lane : B S.m → Stack.Outer x y → Fin D.d
  separate : ∀ i j a b, holders.core i a = holders.core j b →
    lane (post.host (holders.core i a)) i = lane (post.host (holders.core j b)) j → i = j
  reach : ∀ i, (Finset.univ.image (holders.core i)).card * D.q ≤ 2 ^ D.h
  strips : Strips (Exterior.ports post)

namespace Assignment
variable {D : Dimensions} {S : Scheme F} {G : Diagram F x y} (t : Assignment D S G)

abbrev inner := t.post.channels D.zpos
abbrev loc := t.holders.loc t.post.host t.post.block
abbrev outerCount := Exterior.lengths t.loc t.lane D.b
abbrev inventory := append t.inner.inventory t.outerCount

theorem inject_names (i j a b) (h : (t.loc i a).1 = (t.loc j b).1)
    (e : t.lane (t.loc i a).1 i = t.lane (t.loc j b).1 j) : i = j :=
  t.separate _ _ _ _ (t.post.host.injective h) e

theorem cap (i : Stack.Outer x y) :
    (Finset.univ.image fun s => (t.loc i s).1).card * D.q ≤ Fintype.card (Packing.Cell D.h) := by
  change (Finset.univ.image (t.post.host ∘ t.holders.core i)).card * D.q ≤ _
  rw [← Finset.image_image, Packing.card_cell]
  exact (Nat.mul_le_mul_right _ Finset.card_image_le).trans (t.reach i)

def exposed := (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose

theorem ext_location (j : outer S t.rows D.z) :
    (t.exposed j).1 = j.val.1 ∧ (t.exposed j).2.1 = j.val.2.1 :=
  (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose_spec.1 j

def pieces : Pieces S t.rows t.inventory D.v D.p :=
  t.post.pieces D.zpos (t.strips.uniform D.zpos) t.exposed t.ext_location

structure Fits : Prop where
  room : Pieces.Room (l := t.inventory) (u := D.u)
  position : ∀ i, size (t.inventory i) D.u ≤ D.v
  reserve : bins t.inventory D.u D.v ≤ D.K

variable (hw : t.Fits)

abbrev layout := make t.inventory D.u D.v D.K D.upos (by positivity) hw.room hw.position hw.reserve
abbrev index := t.pieces.index hw.room

def endpoint (i : Stack.Outer x y) (s : Packing.Cell D.h) (k : Fin D.b) : Endpoints t.inventory :=
  extendR _ _ (Exterior.point t.loc t.lane D.b ((i, s), k))

def coordinate (q : Endpoints t.inventory) : Fin D.u :=
  t.index hw q.1 q.2.1 q.2.2

def Registered (rows : B S.m → B S.h → D.Source) : Prop :=
  ∀ i j k c s b, rows i j k = some (c, s, b) ↔
    ∃ a : Stack.Outer x y, t.loc a s = (i, j) ∧ t.lane i a = c ∧ t.coordinate hw (t.endpoint a s b) = k

theorem end_bit (i : Stack.Outer x y) (s : Packing.Cell D.h) (k : Fin D.b) (j : Fin D.z) :
    t.pieces.slots (Exterior.ports t.post (((i, s), k), j)).val =
      (t.endpoint i s k, finProdFinEquiv.symm j) := by
  have e := (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose_spec.2 ((i, s), k) j
  let u := t.exposed.symm (Exterior.point t.loc t.lane D.b ((i, s), k))
  change Exterior.ports t.post (((i, s), k), j) = toOuter t.pieces.uniform u j at e
  rw [e]
  unfold toOuter Pieces.slots
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map]
  unfold pieces
  rw [t.post.pieces_outer _ _ _ _ u]
  simp only [u, Equiv.apply_symm_apply, endpoint]

end Assignment
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
open PackRows Coloring Assembly Classical

variable {F Z X : Type} (D : Dimensions) (S : Scheme F)

abbrev Description (Z : Type) := (Z → Bool) → Descriptor (2 ^ S.h) (D.PortCount S) S.ℓ
abbrev Extras (Z : Type) := (Z → Bool) → Fin D.d → Fin D.v → D.ExteriorBits → Bool
abbrev Group := B S.m × Fin (D.PortCount S)
abbrev Counts := Inventory (2 ^ S.m) (2 ^ S.h) (D.PortCount S)
abbrev CodeFits := 2 * S.m + D.r ≤ D.a

structure FitsControls (Z : Type) [Fintype Z] (w j cap t p : ℕ) : Prop where
  lower : w ≤ j
  upper : j + 1 ≤ 2 * w
  gates : 3 ≤ cap
  large : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap
  desc : Fintype.card Z + (D.r + 1) < j
  short : Fintype.card (BinKey D.v Z) + Fintype.card (D.BinOutput S) < j
  hosts : j + 2 * S.m + 2 ≤ 4 * w
  names : j + D.e + 2 ≤ 4 * w
  slots : 2 ^ S.m * (D.PortCount S) + D.K * (2 * D.v) ≤ 2 ^ j
  code : D.CodeFits S
  head : D.a + 2 ≤ 4 * w
  hosts_fit : 2 * S.m ≤ t * p
  names_fit : D.e ≤ t * p
  slice : (2 * D.v) ^ 2 + 2 * (2 * D.v * p) < j
  slices : D.K * t ≤ 2 ^ j

def exteriorLane (j : Fin (D.PortCount S)) : Option (Fin D.d) :=
  if h : j.val < 2 * 2 ^ S.d then none else
    some ⟨j.val - 2 * 2 ^ S.d, by have := j.isLt; unfold PortCount at this; omega⟩

def flags (code : D.Description S Z) (user : D.Extras Z)
    (x : Z → Bool) (j : Fin (D.PortCount S)) (k : Fin D.v) : D.User → Bool :=
  Sum.elim (Channels.short (Channels.source (2 ^ S.d) D.d D.u D.v (code x).len j k.val))
    (fun z => (D.exteriorLane S j).elim false (fun p => user x p k z))

def longNames (s : S.format.obj) (p : D.Group S) : Channels.Long S.m → Bool :=
  Channels.long (Channels.names (fun i => (s i).1) p.1 p.2)

def extNames (names : B S.m → Fin D.d → D.Names → Bool) (p : D.Group S) : D.Names → Bool :=
  fun j => (D.exteriorLane S p.2).elim false (fun k => names p.1 k j)

def chooseBits {Y : Type} (f : Fin D.K → D.BinOutput S → Y) (i : Fin D.K)
    (p : Fin (2 * D.v) × Fin (2 * D.v)) : Y := f i (.inr (p.1, .inr (.inl p.2)))

def shortBits {Y : Type} (f : Fin D.K → D.BinOutput S → Y) (r : D.Addr)
    (j : Channels.Short D.r) : Y := f r.1 (.inr (r.2, .inr (.inr (.inl j))))

def fetch {Y : Type} (anc : D.Group S ↪ D.Addr) (b : Fin D.K → D.BinOutput S → Bool)
    (labels : D.Group S → Y → Bool) (i : D.Addr) (k : Y) : Bool :=
  (readIndex D.r (D.chooseBits S b i.1) i.2).elim false fun j =>
    Function.extend anc (fun a => labels a k) (fun _ => false) (i.1, j)

def decideRows (hn : D.CodeFits S) (code : D.Description S Z) (user : D.Extras Z)
    (sd : B S.m → Z → Bool) (r : S.format.obj) (ext : B S.m → Fin D.d → D.Names → Bool)
    (l : D.Counts S) (hs : ∀ i, size (l i) D.u ≤ D.v) (hk : bins l D.u D.v ≤ D.K) :
    D.Decisions S → Bool :=
  let a := anchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk
  let b g := binFunction D.u code (D.flags S code user) (anchored a sd g)
  let e := portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk
  Sum.elim (Function.uncurry b) fun i =>
    Sum.elim (Channels.merge hn (D.fetch S e b (D.longNames S r) i.1) (D.shortBits S b i.1))
      (D.fetch S e b (D.extNames S ext) i.1) i.2

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
open PackRows Coloring Assembly Classical Transcript

variable {F Z X : Type} (D : Dimensions) (S : Scheme F)

private def hostTap (ts : S.format.pins → X ⊕ Bool) (a : D.Group S) : Channels.Long S.m → X ⊕ Bool :=
  let own := Sum.inr ∘ (Format.addr S.m).code a.1
  if h : a.2.val < 2 * 2 ^ S.d then
    let k := Channels.decodeLane ⟨a.2.val, h⟩
    let other j := ts (a.1, .inl (k.2, j))
    if k.1 then Sum.elim other own else Sum.elim own other
  else Sum.elim own own

private theorem hostTap_eq (ts : S.format.pins → X ⊕ Bool) (x : X → Bool) :
    (fun a => Sum.elim x id ∘ D.hostTap S ts a) =
      D.longNames S (S.format.code.symm (Sum.elim x id ∘ ts)) := by
  let r := S.format.code.symm (Sum.elim x id ∘ ts)
  have he (i : B S.m) (j : B S.d) (t : slots (word S.m)) :
      Sum.elim x id (ts (i, .inl (j, t))) = (Format.addr S.m).code ((r i).1 j) t :=
    (congrFun (S.format.code.apply_symm_apply (Sum.elim x id ∘ ts)) (i, .inl (j, t))).symm
  funext a t
  unfold hostTap longNames Channels.names
  by_cases h : a.2.val < 2 * 2 ^ S.d
  · simp only [dite_eq_left h]
    cases (Channels.decodeLane ⟨a.2.val, h⟩).1 <;> cases t <;> first | rfl | exact he _ _ _
  · simp only [dite_eq_right h]
    cases t <;> rfl

private def extTap (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool) (p : D.Group S)
    (j : D.Names) : X ⊕ Bool :=
  (D.exteriorLane S p.2).elim (.inr false) (fun k => ext p.1 k j)

private theorem extTap_eq (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool) (x : X → Bool) :
    (fun p => Sum.elim x id ∘ D.extTap S ext p) = D.extNames S (fun i j => Sum.elim x id ∘ ext i j) := by
  funext p k
  unfold extTap extNames
  simp only [Function.comp_apply]
  cases D.exteriorLane S p.2 <;> rfl

private theorem fetch_eq {Y : Type} (e : D.Group S ↪ D.Addr)
    (b : Fin D.K → D.BinOutput S → X ⊕ Bool) (src : D.Group S → Y → X ⊕ Bool) (x : X → Bool) :
    delivered e src (readIndex D.r) (D.chooseBits S b) x =
      D.fetch S e (fun i => Sum.elim x id ∘ b i) (fun p => Sum.elim x id ∘ src p) := rfl

private theorem tape_ok {A B C Y Z : Type} (b : A → B → Bool)
    (l : (A → B → Bool) → C → Y → Bool) (r : (A → B → Bool) → C → Z → Bool)
    (x : (A × B) ⊕ (C × (Y ⊕ Z)) → Bool) :
    let p i j := x (.inl (i, j))
    (∀ i, p i = b i) ∧ (∀ i, (fun j => x (.inr (i, .inl j))) = l p i) ∧
      (∀ i, (fun j => x (.inr (i, .inr j))) = r p i) ↔
        x = Sum.elim (Function.uncurry b) (fun i => Sum.elim (l b i.1) (r b i.1) i.2) := by
  intro p
  constructor
  · rintro ⟨a, h, k⟩
    rw [funext a] at h k
    funext i
    rcases i with ⟨i, j⟩ | ⟨i, j|j⟩
    · exact congrFun (a i) j
    · exact congrFun (h i) j
    · exact congrFun (k i) j
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable [Field F] [Fintype X] [Fintype Z] {w j cap t p : ℕ} (h : D.FitsControls S Z w j cap t p)
    (ts : S.format.pins → X ⊕ Bool) (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool)
    (sd : B S.m → Z → X ⊕ Bool) (dst : D.Decisions S → X ⊕ Bool)
    (code : D.Description S Z) (user : D.Extras Z)

theorem controls_net :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 16 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : D.Counts S) (hs : ∀ i, size (l i) D.u ≤ D.v) (hk : bins l D.u D.v ≤ D.K),
        (∀ i, (code (Sum.elim x id ∘ sd i)).len = l i) →
        f x = if Sum.elim x id ∘ dst = D.decideRows S h.code code user (fun i => Sum.elim x id ∘ sd i)
          (S.format.code.symm (Sum.elim x id ∘ ts)) (fun i j => Sum.elim x id ∘ ext i j) l hs hk
          then 1 else 0 := by
  let len x := size (code x).len D.u
  let b i j := dst (.inl (i, j))
  let head i j := dst (.inr (i, .inl j))
  let name i j := dst (.inr (i, .inr j))
  let read := readIndex D.r
  let ctrl := D.chooseBits S b
  have hp : 0 < D.PortCount S := by unfold PortCount; positivity
  have hsize : 2 ^ S.m + D.K * D.v ≤ 2 ^ j :=
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ hp) (Nat.mul_le_mul_left _ (by omega))).trans h.slots
  have hsli : Fintype.card (Fin (2 * D.v) × Fin (2 * D.v)) + 2 * ((2 * D.v) * Fintype.card (Fin p)) < j := by
    simpa [pow_two] using h.slice
  have ht : D.K * Fintype.card (Fin t) ≤ 2 ^ j := by simpa using h.slices
  obtain ⟨a, ha, ea⟩ := bin_service F len code (D.flags S code user) sd b h.lower h.upper h.gates h.large
    h.desc hsize h.short
  obtain ⟨e₁⟩ : Nonempty (Channels.Long S.m ↪ Fin t × Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Channels.Long, two_mul] using h.hosts_fit)
  obtain ⟨g, hg, eg⟩ := Channels.header_net (m := 2 ^ S.h) (u := D.u) F len sd (D.hostTap S ts)
    read ctrl (D.shortBits S b) head h.code h.head e₁ h.lower h.upper h.gates h.large
    h.desc h.hosts h.slots hp hsli ht
  obtain ⟨e₂⟩ : Nonempty (D.Names ↪ Fin t × Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Names] using h.names_fit)
  obtain ⟨k, hk, ek⟩ := port_relay (m := 2 ^ S.h) (u := D.u) F len sd (D.extTap S ext)
    read ctrl name e₂ h.lower h.upper h.gates h.large h.desc (by simpa [Names] using h.names)
    h.slots hp hsli ht
  have net := wide_mul h.gates ha (wide_mul h.gates hg hk)
  refine ⟨fun x => a x * (g x * k x), ?_, fun x l hs hr he => ?_⟩
  · intro a i
    obtain ⟨s, hv, hv'⟩ := net a i
    exact ⟨s, hv.trans (by omega), hv'⟩
  have hl (i) : len (Sum.elim x id ∘ sd i) = counts l D.u i := by unfold len counts; rw [he]
  change a x * (g x * k x) = _
  rw [ea _ l hs hr hl, eg _ l hs hr hl, ek _ l hs hr hl]
  simp only [read, ctrl, D.fetch_eq, D.hostTap_eq, D.extTap_eq, ite_mul, one_mul, zero_mul, ← ite_and]
  let e := portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hr
  let left y i := Channels.merge h.code
    (D.fetch S e y (D.longNames S (S.format.code.symm (Sum.elim x id ∘ ts))) i) (D.shortBits S y i)
  let right y := D.fetch S e y (D.extNames S (fun i j => Sum.elim x id ∘ ext i j))
  congr 1
  exact propext (tape_ok _ left right (Sum.elim x id ∘ dst))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

variable {Z A : Type} {H u K m d ℓ r : ℕ} {code : (Z → Bool) → Descriptor m d ℓ}
    {l : Inventory H m d} {hs : ∀ i, size (l i) u ≤ 2 ^ r} {hk : bins l u (2 ^ r) ≤ K}
    {ix : Index l u} {f : Label H m ℓ} {src : Fin H → Z → Bool}
    {inp : Fin K → BinKey (2 ^ r) Z → Bool} (b : BinData code l u (2 ^ r) K (Nat.two_pow_pos _) hs hk ix f src inp)
    (flags : (Z → Bool) → Fin d → Fin (2 ^ r) → A → Bool)
    (hu : 0 < u) (ha : ∀ i j, arity (l i) j ≤ u)

include b in
theorem BinData.user_at (p : PortRows l u) (a : A) :
    let i := ((make l u (2 ^ r) K hu (Nat.two_pow_pos r) ha hs hk)).portLoc p
    binFunction u code flags (inp i.1) (.inr (i.2, .inr (.inr a))) =
      flags (src p.1) p.2.1 (p.2.2.castLE (ports_le hs ..)) a := by
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [b.user flags hu ha]
  constructor
  · rintro ⟨p', h, k, hk', hw⟩
    have := ((make l u (2 ^ r) K hu (Nat.two_pow_pos r) ha hs hk)).portLoc.injective h
    subst p'
    rw [show k = p.2.2.castLE (ports_le hs ..) from Fin.ext hk'] at hw
    exact hw
  · exact fun hh => ⟨p, rfl, _, rfl, hh⟩

include b in
theorem BinData.user_off (i : Address (2 ^ r) K) (hi : i ∉ Set.range ((make l u (2 ^ r) K hu (Nat.two_pow_pos r) ha hs hk)).portLoc) (a : A) :
    binFunction u code flags (inp i.1) (.inr (i.2, .inr (.inr a))) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p, hp, _⟩ := (b.user flags hu ha i a).mp h
  exact hi ⟨p, hp⟩

include b in
theorem BinData.read_port (p : PortRows l u) :
    let i := ((make l u (2 ^ r) K hu (Nat.two_pow_pos r) ha hs hk)).portLoc p
    readIndex r (fun y => binFunction u code flags (inp i.1) (.inr (y.1, .inr (.inl y.2)))) i.2 =
      some (((portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk)) (p.1, p.2.1)).2 := by
  intro i
  refine readIndex_eq (fun k => ?_)
  rw [b.choose flags hu ha]
  exact ⟨fun ⟨q, hq, eq⟩ => ((make l u (2 ^ r) K hu (Nat.two_pow_pos r) ha hs hk)).portLoc.injective hq ▸ eq, fun h => ⟨p, rfl, h⟩⟩

include b in
theorem BinData.read_off (i : Address (2 ^ r) K) (hi : i ∉ Set.range ((make l u (2 ^ r) K hu (Nat.two_pow_pos r) ha hs hk)).portLoc) :
    readIndex r (fun y => binFunction u code flags (inp i.1) (.inr (y.1, .inr (.inl y.2)))) i.2 = none := by
  apply dite_eq_right
  rintro ⟨j, hj⟩
  obtain ⟨p, hp, _⟩ := (b.choose flags hu ha i j).mp hj
  exact hi ⟨p, hp⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly PackRows Coloring Classical

namespace Dimensions

variable {F Z Y : Type} {D : Dimensions} {S : Scheme F}
    {l : D.Counts S} {hs : ∀ i, size (l i) D.u ≤ D.v} {hk : bins l D.u D.v ≤ D.K}
    {code : D.Description S Z} {ix : Index l D.u} {f : PackRows.Label (2 ^ S.m) (2 ^ S.h) S.ℓ}
    {sd : B S.m → Z → Bool} {inp : Fin D.K → BinKey D.v Z → Bool}
    (data : BinData code l D.u D.v D.K (Nat.two_pow_pos _) hs hk ix f sd inp)
    (user : D.Extras Z) (ha : ∀ i j, arity (l i) j ≤ D.u)

include data in
private theorem fetch_at (y : D.Group S → Y → Bool) (p : PortRows l D.u) :
    D.fetch S (portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk) ((fun g => binFunction D.u code (D.flags S code user) (inp g))) y (((make l D.u D.v D.K D.upos (Nat.two_pow_pos _) ha hs hk)).portLoc p) = y (p.1, p.2.1) := by
  let i := ((make l D.u D.v D.K D.upos (Nat.two_pow_pos _) ha hs hk)).portLoc p
  have hb : i.1 = (((portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk)) (p.1, p.2.1)).1 := rfl
  have hr : readIndex D.r (D.chooseBits S ((fun g => binFunction D.u code (D.flags S code user) (inp g))) i.1) i.2 = some (((portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk)) (p.1, p.2.1)).2 :=
    data.read_port (D.flags S code user) D.upos ha p
  funext k
  change D.fetch S (portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk) ((fun g => binFunction D.u code (D.flags S code user) (inp g))) y i k = _
  rw [fetch, hr, Option.elim_some, hb, Prod.mk.eta, ((portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk)).injective.extend_apply]

include data in
private theorem fetch_off (y : D.Group S → Y → Bool) (i : D.Addr) (h : i ∉ Set.range ((make l D.u D.v D.K D.upos (Nat.two_pow_pos _) ha hs hk)).portLoc) :
    D.fetch S (portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk) ((fun g => binFunction D.u code (D.flags S code user) (inp g))) y i = fun _ => false := by
  have hr : readIndex D.r (D.chooseBits S ((fun g => binFunction D.u code (D.flags S code user) (inp g))) i.1) i.2 = none :=
    data.read_off (D.flags S code user) D.upos ha i h
  funext k
  rw [fetch, hr, Option.elim_none]

end Dimensions

namespace Assignment

variable {F Z : Type} [Field F] {x y : Wire} {S : Scheme F} {D : Dimensions} {G : Diagram F x y}
    (t : Assignment D S G) (hw : t.Fits) (hc : D.CodeFits S) (user : D.Extras Z) (sd : B S.m → Z → Bool)
    (ext : B S.m → Fin D.d → D.Names → Bool)

structure Observed (v : D.Decisions S → Bool) : Prop where
  moves : ∀ i b, v (.inl (i, .inl b)) = (t.layout hw).moves i b
  format : ∀ i b, v (.inl (i.1, .inr (i.2, .inl b))) = (t.layout hw).format (t.index hw) (labels S t.rows) i b
  head : ∀ i b, v (.inr (i, .inl b)) =
    MatrixExponent.bits (word (D.a + 2)) (t.inner.header (t.layout hw) hw.position (Channels.code hc) i) b
  flags : ∀ (a : PortRows t.inventory D.u) b, let i := (t.layout hw).portLoc a
    v (.inl (i.1, .inr (i.2, .inr (.inr (.inr b))))) =
      (D.exteriorLane S a.2.1).elim false
        (fun k => user (sd a.1) k (a.2.2.castLE (ports_le hw.position ..)) b)
  name : ∀ (a : PortRows t.inventory D.u) b,
    v (.inr ((t.layout hw).portLoc a, .inr b)) = D.extNames S ext (a.1, a.2.1) b
  flags_off : ∀ i ∉ Set.range (t.layout hw).portLoc, ∀ b,
    v (.inl (i.1, .inr (i.2, .inr (.inr (.inr b))))) = false
  name_off : ∀ i ∉ Set.range (t.layout hw).portLoc, ∀ b, v (.inr (i, .inr b)) = false

theorem observed (code : D.Description S Z)
    (hlen : ∀ i, (code (sd i)).len = t.inventory i)
    (hlabel : ∀ i, (code (sd i)).label = labels S t.rows i)
    (hslot : ∀ i j p (k : Fin (t.inventory i j p)),
      (code (sd i)).slot j p k.val = (t.index hw i j ⟨p, k⟩).val) :
    t.Observed hw hc user sd ext
      (D.decideRows S hc code user sd t.rows ext t.inventory hw.position hw.reserve) := by
  let flags := D.flags S code user
  let a := anchor t.inventory D.u D.v D.K (Nat.two_pow_pos _) hw.position hw.reserve
  let e := portAnchor t.inventory D.u D.v D.K (Nat.two_pow_pos _) hw.position hw.reserve
  let b (g) := binFunction D.u code flags (anchored a sd g)
  let L := t.layout hw
  have data := BinData.anchored (Nat.two_pow_pos _) hw.position hw.reserve hlen hlabel hslot
  have atPort (p : PortRows t.inventory D.u) (j : D.User) :
      b (L.portLoc p).1 (.inr ((L.portLoc p).2, .inr (.inr j))) =
        flags (sd p.1) p.2.1 (p.2.2.castLE (ports_le hw.position ..)) j :=
    data.user_at flags D.upos hw.room p j
  have offPort (i : D.Addr) (h : i ∉ Set.range L.portLoc) (j : D.User) :
      b i.1 (.inr (i.2, .inr (.inr j))) = false := data.user_off flags D.upos hw.room i h j
  refine ⟨data.moves flags D.upos hw.room, data.format flags D.upos hw.room,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    change Channels.merge hc (D.fetch S e b (D.longNames S t.rows) i) (D.shortBits S b i) k =
      MatrixExponent.bits (word (D.a + 2)) (t.inner.header L hw.position (Channels.code hc) i) k
    by_cases hi : i ∈ Set.range L.portLoc
    · obtain ⟨p, rfl⟩ := hi
      have hlong : D.fetch S e b (D.longNames S t.rows) (L.portLoc p) =
          Channels.long (Channels.names (fun i => (t.rows i).1) p.1 p.2.1) :=
        Dimensions.fetch_at data user hw.room _ p
      have hshort : D.shortBits S b (L.portLoc p) = Channels.short
          (Channels.source (2 ^ S.d) D.d D.u D.v (t.inventory p.1) p.2.1 p.2.2.val) := by
        funext j
        have he := atPort p (.inl j)
        simpa only [Dimensions.shortBits, flags, Dimensions.flags, Sum.elim_inl, hlen, Fin.val_castLE] using he
      rw [hlong, hshort, Channels.merge_eq]
      obtain ⟨i, j, r⟩ := p
      rw [t.post.header_eq_fill D.zpos L hw.position (Channels.code hc) D.upos]
    · have hshort : D.shortBits S b i = Channels.short none := funext fun j => offPort i hi (.inl j)
      rw [hshort, Channels.merge_none, t.inner.header_absent L hw.position (Channels.code hc) i hi]
  · exact fun p j => atPort p (.inr j)
  · exact fun p j => congrFun (Dimensions.fetch_at data user hw.room (D.extNames S ext) p) j
  · exact fun i hi j => offPort i hi (.inr j)
  · exact fun i hi j => congrFun (Dimensions.fetch_off data user hw.room (D.extNames S ext) i hi) j

end Assignment
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

def Stage (R : ℕ → ℕ → ℕ → ℕ → Prop) (n e J : ℕ) (β δ a ξ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  ∀ j d s u M : ℕ, j < J → 1 ≤ d → R j d s u →
    (u : ℝ) ≤ h ^ (β + (1 + δ) * a * j) →
    s ≤ M → n ≤ M → (M : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) →
    (d : ℝ) * e ≤ M * h ^ (-(2 * a)) →
    ∃ r s' u' : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (n : ℝ) ^ ξ ∧ R (j + 1) (d * r) s' u' ∧
      (s' : ℝ) ≤ (M : ℝ) * r * h ^ (-((1 - δ) * a)) ∧
      (u' : ℝ) ≤ h ^ (β + (1 + δ) * a * (j + 1))

def Finish (T : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → ℕ → Prop) (n J : ℕ)
    (ρ C : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  ∀ d s u : ℕ, 1 ≤ d → R J d s u →
    ∃ m : ℕ, T (d * 2 ^ u) m ∧
      (m : ℝ) ≤ C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ

private theorem budget {m n e d h η x a : ℝ} (hn : 1 ≤ n) (hne : n ≤ e)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hm : e * h ^ η ≤ m)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hs : 2 * a + x ≤ η)
    (hm' : m ≤ n ^ (21 / 20 : ℝ)) (hd' : d ≤ n ^ (1 / 40 : ℝ))
    (hfour : 4 ≤ n ^ (1 / 40 : ℝ)) :
    let M := ⌊4 * m * d * h ^ (-x)⌋₊
    n ≤ (M : ℝ) ∧ (M : ℝ) ≤ n ^ (11 / 10 : ℝ) ∧ d * e ≤ M * h ^ (-(2 * a)) := by
  have he : 1 ≤ e := hn.trans hne
  have hm₀ : 0 ≤ m := le_trans (by positivity) hm
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  let z := d * e * h ^ (2 * a)
  have hnz : n ≤ z := calc
    n ≤ e := hne
    _ ≤ d * e := le_mul_of_one_le_left (by positivity) hd
    _ ≤ z := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hh (by positivity))
  have hz : z ≤ m * d * h ^ (-x) := by
    rw [Real.rpow_neg hh₀.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      z * h ^ x = d * (e * h ^ (2 * a + x)) := by
        rw [Real.rpow_add hh₀]; unfold z; ring
      _ ≤ d * (e * h ^ η) := by gcongr
      _ ≤ m * d := by rw [mul_comm m]; gcongr
  let M := ⌊4 * m * d * h ^ (-x)⌋₊
  have hzM : z ≤ (M : ℝ) := by
    have hf : 4 * m * d * h ^ (-x) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨hnz.trans hzM, ?_, ?_⟩
  · calc
      (M : ℝ) ≤ 4 * m * d * h ^ (-x) := Nat.floor_le (by positivity)
      _ ≤ 4 * m * d := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr hx))
      _ ≤ n ^ (1 / 40 : ℝ) * n ^ (21 / 20 : ℝ) * n ^ (1 / 40 : ℝ) := by gcongr
      _ = n ^ (11 / 10 : ℝ) := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num
  · change d * e ≤ (M : ℝ) * h ^ (-(2 * a))
    rw [Real.rpow_neg hh₀.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hzM

private theorem stages {R : ℕ → ℕ → ℕ → ℕ → Prop} {n m e J : ℕ}
    {β δ a ξ η : ℝ} (ha : 0 < a) (hd : δ ≤ 1) (hξ : 0 < ξ)
    (hroom : 2 * a + (1 - δ) * a * J ≤ η) (hcard : ξ * J ≤ 1 / 40)
    (hn : 1 ≤ n) (hne : n ≤ e) (hfour : 4 ≤ (n : ℝ) ^ (1 / 40 : ℝ))
    (hm : (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ))
    (hinit : ∃ s u : ℕ, R 0 1 s u ∧ s ≤ 4 * m ∧ u ≤ 3)
    (hstage : Stage R n e J β δ a ξ) :
    let h : ℝ := Nat.clog 2 n
    1 ≤ h → 3 ≤ h ^ β → (e : ℝ) * h ^ η ≤ m →
    ∃ d s u : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ (ξ * J) ∧ R J d s u ∧
      (s : ℝ) ≤ 4 * m * d * h ^ (-((1 - δ) * a * J)) ∧
      (u : ℝ) ≤ h ^ (β + (1 + δ) * a * J) := by
  intro h hh hthree he
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  let x := (1 - δ) * a
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hd) ha.le
  suffices ∀ j : ℕ, j ≤ J → ∃ d s u : ℕ,
      1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ (ξ * j) ∧ R j d s u ∧
      (s : ℝ) ≤ 4 * m * d * h ^ (-(x * j)) ∧
      (u : ℝ) ≤ h ^ (β + (1 + δ) * a * j) from this J le_rfl
  intro j hj
  induction j with
  | zero =>
    obtain ⟨s, u, hR, hs, hu⟩ := hinit
    refine ⟨1, s, u, le_rfl, by simp, hR, ?_, ?_⟩
    · simpa using (by exact_mod_cast hs : (s : ℝ) ≤ 4 * m)
    · simpa using (show (u : ℝ) ≤ 3 by exact_mod_cast hu).trans hthree
  | succ j ih =>
    have hj' : j ≤ J := Nat.le_of_succ_le hj
    obtain ⟨d, s, u, hd₁, hdj, hR, hs, hu⟩ := ih hj'
    have hξj : ξ * j ≤ 1 / 40 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj') hξ.le).trans hcard
    have hd' := hdj.trans (Real.rpow_le_rpow_of_exponent_le hn₁ hξj)
    have hroom' : 2 * a + x * j ≤ η := by
      apply le_trans _ hroom
      change 2 * a + x * j ≤ 2 * a + x * J
      gcongr
    let M := ⌊4 * (m : ℝ) * d * h ^ (-(x * j))⌋₊
    obtain ⟨hnM, hM, heM⟩ := budget hn₁ (by exact_mod_cast hne) (by exact_mod_cast hd₁)
      hh he ha.le (by positivity) hroom' hm hd' hfour
    obtain ⟨r, s', u', hr, hr', hR', hs', hu'⟩ :=
      hstage j d s u M hj hd₁ hR hu (Nat.le_floor hs) (Nat.cast_le.mp hnM) hM heM
    refine ⟨d * r, s', u', Nat.mul_pos hd₁ hr, ?_, hR', ?_, by simpa using hu'⟩
    · rw [Nat.cast_succ, mul_add, mul_one, Real.rpow_add hn₀, Nat.cast_mul]
      exact mul_le_mul hdj hr' (by positivity) (by positivity)
    · have hM' : (M : ℝ) ≤ 4 * m * d * h ^ (-(x * j)) := Nat.floor_le (by positivity)
      calc
        _ ≤ (M : ℝ) * r * h ^ (-x) := hs'
        _ ≤ (4 * m * d * h ^ (-(x * j))) * r * h ^ (-x) := by gcongr
        _ = 4 * m * (d * r : ℕ) * h ^ (-(x * (j.succ : ℝ))) := by
          rw [Nat.cast_succ, Nat.cast_mul, mul_add, mul_one, neg_add, Real.rpow_add hh₀]
          ring

private theorem lookup_cost {s u m d : ℕ} {C h ρ γ x b : ℝ}
    (hh : 1 ≤ h) (hC : 0 < C) (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hs : (s : ℝ) ≤ 4 * m * d * h ^ (-x)) (hu : (u : ℝ) ≤ h ^ b)
    (hcost : (4 * (2 : ℝ) ^ ρ * C) * (Real.log h) ^ 2 ≤ h ^ γ)
    (hgap : 2 * γ = x - b * ρ) :
    C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ ≤
      (d * 2 ^ u : ℕ) * ((m : ℝ) * h ^ (-γ)) := by
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hu' : (1 + (u : ℝ)) ^ ρ ≤ (2 : ℝ) ^ ρ * h ^ (b * ρ) := by
    rw [Real.rpow_mul hh₀.le, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hρ.le
    linarith [Real.one_le_rpow hh hb]
  calc
    _ ≤ C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * (4 * m * d * h ^ (-x)) *
        ((2 : ℝ) ^ ρ * h ^ (b * ρ)) := by gcongr
    _ = (d * 2 ^ u : ℕ) * (m : ℝ) * h ^ (-x + b * ρ) *
        ((4 * (2 : ℝ) ^ ρ * C) * (Real.log h) ^ 2) := by
      rw [Real.rpow_add hh₀]; push_cast; ring
    _ ≤ (d * 2 ^ u : ℕ) * (m : ℝ) * h ^ (-x + b * ρ) * h ^ γ := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hh₀, show -x + b * ρ + γ = -γ by linarith, mul_assoc]

theorem shave {ρ η : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) :
    ∃ γ δ β : ℝ, 0 < γ ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ 0 < β ∧ β ≤ 1 / 2 ∧
    ∀ α : ℝ, 0 < α → ∃ (a : ℝ) (J : ℕ), 0 < a ∧ a < α ∧ 0 < J ∧
      β + (1 + δ) * a * J ≤ 1 / 2 ∧
    ∀ κ : ℝ, 0 < κ → ∃ ξ : ℝ, 0 < ξ ∧ ∀ C : ℝ, 0 < C →
    ∀ᶠ n : ℕ in atTop, ∀ (m e : ℕ) (T : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → ℕ → Prop),
      n ≤ e → (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) → T 1 m →
      (∃ s u : ℕ, R 0 1 s u ∧ s ≤ 4 * m ∧ u ≤ 3) →
      Stage R n e J β δ a ξ → Finish T R n J ρ C →
      ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ κ ∧ T d m' ∧
        let h : ℝ := Nat.clog 2 n
        (m' : ℝ) ≤ d * ((m : ℝ) * h ^ (-γ) + (e : ℝ) * h ^ η) := by
  let δ := (1 - ρ) / 10
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1 / 10 := by dsimp [δ]; linarith
  let A := min 1 η / 8
  have hA : 0 < A := by unfold A; positivity
  have hA₁ : A ≤ 1 / 8 := by dsimp [A]; linarith [min_le_left 1 η]
  have hAη : 3 * A ≤ η := by dsimp [A]; linarith [min_le_right 1 η]
  let β := δ * A
  let b := β + (1 + δ) * A
  let x := (1 - δ) * A
  let γ := (x - b * ρ) / 2
  have hβ : 0 < β := mul_pos hd hA
  have hβb : β ≤ b := le_add_of_nonneg_right (by positivity)
  have hb : b ≤ 1 / 2 := by
    unfold b β
    nlinarith
  have hgap : 2 * γ = x - b * ρ := by unfold γ; ring
  have hγ : 0 < γ := by
    have hw : 0 < 1 - δ - (1 + 2 * δ) * ρ := by
      have : δ * ρ ≤ δ := mul_le_of_le_one_right hd.le hρ'.le
      unfold δ at *
      linarith
    apply half_pos
    convert mul_pos hw hA using 1
    unfold x b β
    ring
  refine ⟨γ, δ, β, hγ, hd, hd', hβ, hβb.trans hb, ?_⟩
  intro α hα
  obtain ⟨J, hJ⟩ := exists_nat_gt (A / α)
  have hJ₀ : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  have hJ₁ : 1 ≤ J := Nat.cast_pos.mp hJ₀
  let a := A / J
  have ha : 0 < a := div_pos hA hJ₀
  have ha' : a < α := (div_lt_iff₀ hJ₀).2 (by linarith [(div_lt_iff₀ hα).1 hJ])
  have haA : a ≤ A := div_le_self hA.le (by exact_mod_cast hJ₁)
  have hAJ : a * J = A := div_mul_cancel₀ _ hJ₀.ne'
  have hxJ : (1 - δ) * a * J = x := by rw [mul_assoc, hAJ]
  have hbJ : β + (1 + δ) * a * J = b := by rw [mul_assoc, hAJ]
  have hroom : 2 * a + (1 - δ) * a * J ≤ η := by
    rw [hxJ]
    unfold x
    nlinarith
  refine ⟨a, J, ha, ha', hJ₁, hbJ.trans_le hb, ?_⟩
  intro κ hκ
  let ξ := min (κ / 2) (1 / 40) / J
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξJ : ξ * J = min (κ / 2) (1 / 40) := div_mul_cancel₀ _ hJ₀.ne'
  refine ⟨ξ, hξ, ?_⟩
  intro C hC
  have hfour : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop 1, tendsto_height.eventually_ge_atTop 1, hfour,
    ((tendsto_rpow_atTop hβ).comp tendsto_height).eventually_ge_atTop 3,
    batch_le (half_pos hκ), tendsto_height.eventually (cost_le (4 * (2 : ℝ) ^ ρ * C) hγ)]
    with n hn hh hf hthree hbatch hcost m e T R hne hm hT hinit hstage hfinish
  let h : ℝ := Nat.clog 2 n
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn

  by_cases he : (m : ℝ) ≤ e * h ^ η
  · refine ⟨1, m, le_rfl, by simpa using Real.one_le_rpow hn₁ hκ.le, hT, ?_⟩
    simp only [Nat.cast_one, one_mul]
    exact he.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨d, s, u, hd₁, hdξ, hR, hs, hu⟩ :=
    stages ha (by linarith) hξ hroom (hξJ.trans_le (min_le_right _ _))
      hn hne hf hm hinit hstage hh hthree (le_of_not_ge he)
  rw [hxJ] at hs
  rw [hbJ] at hu
  have hdκ := hdξ.trans
    (Real.rpow_le_rpow_of_exponent_le hn₁ (hξJ.trans_le (min_le_left _ _)))
  have huκ := hbatch u (hu.trans (Real.rpow_le_rpow_of_exponent_le hh hb))
  obtain ⟨m', hT', hm'⟩ := hfinish d s u hd₁ hR
  refine ⟨d * 2 ^ u, m', Nat.mul_pos hd₁ (by positivity), ?_, hT', ?_⟩
  · push_cast
    calc
      _ ≤ (n : ℝ) ^ (κ / 2) * (n : ℝ) ^ (κ / 2) :=
        mul_le_mul hdκ huκ (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]
  · exact (hm'.trans (lookup_cost hh hC hρ (hβ.le.trans hβb) hs hu hcost hgap)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

section

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

variable {F K : Type} [Field F] [Field K] {x y : Wire}

private theorem Labeled.join {k : Val x → Val y → K} {d r B s u : ℕ}
    (h : Labeled (power (power k d) r) B s u) : Labeled (power k (d * r)) B s u := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨f, hf, ef⟩ := (Rewire.joinCopies x d r).inverse
  obtain ⟨g, hg, eg⟩ := (Rewire.joinCopies y d r).inverse
  have he : (fun a b => power (power k d) r (f a) (g b)) = power k (d * r) := by
    funext a b
    rw [← power_join, (ef _ a).mpr rfl, (eg _ b).mpr rfl]
  exact ⟨L, hL, he ▸ (h.pre hf).post hg⟩

private theorem stages {n J : ℕ} {B : ℕ → ℕ} {β δ a ξ : ℝ}
    (h : ∀ j : ℕ, j < J → ArityStep K n (B j) (B (j + 1)) (β + (1 + δ) * a * j) δ a ξ)
    (k : Val x → Val y → K) :
    Shaving.Stage (fun j d s u => Labeled (power k d) (B j) s u)
      n (wd x + wd y) J β δ a ξ := by
  intro j d s u M hj _ hk hu hs hn hM he
  obtain ⟨r, s', u', hr, hr', hnet, hsize, hmax⟩ :=
    h j hj _ _ _ s u M hk hu hs hn hM (by simpa only [wd_copies, ← Nat.mul_add, Nat.cast_mul] using he)
  refine ⟨r, s', u', hr, hr', hnet.join, hsize, ?_⟩
  rwa [show β + (1 + δ) * a * (j + 1) = (β + (1 + δ) * a * j) + (1 + δ) * a by ring]

private theorem map_power (f : F →+* K) (k : Val x → Val y → F) (d : ℕ) :
    power (fun a b => f (k a b)) d = fun a b => f (power k d a b) := by
  induction d with
  | zero => simp [power]
  | succ d ih => funext a b; simp only [power, map_mul, ih]

private theorem finish_cost {u s e d v v' D : ℕ} {A C H ρ : ℝ}
    (hA : 1 ≤ A) (hρ : 0 ≤ ρ) (hd : 1 ≤ D) (hD : (D : ℝ) ≤ C * Real.log H)
    (hs : d * e ≤ s) (hv : (v : ℝ) ≤ A * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ)
    (hv' : v' ≤ 288 * D ^ 2 * v) :
    ((v' + d * 2 ^ u * e : ℕ) : ℝ) ≤
      289 * A * C ^ 2 * (Real.log H) ^ 2 * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ := by
  let X := A * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ
  have hX : 0 ≤ X := by unfold X; positivity
  have hrp : 1 ≤ (1 + (u : ℝ)) ^ ρ := Real.one_le_rpow (by simp) hρ
  have hbits : ((d * 2 ^ u * e : ℕ) : ℝ) ≤ X := by
    have hde : (d : ℝ) * e ≤ s := by exact_mod_cast hs
    push_cast
    calc
      _ = 1 * (2 : ℝ) ^ u * (d * (e : ℝ)) * 1 := by ring
      _ ≤ X := by unfold X; gcongr
  have hd' : 1 ≤ (D : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hd)
  have hv'' : (v' : ℝ) ≤ 288 * (D : ℝ) ^ 2 * v := by exact_mod_cast hv'
  rw [Nat.cast_add]
  calc
    _ ≤ 288 * (D : ℝ) ^ 2 * X + (D : ℝ) ^ 2 * X := add_le_add (hv''.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
        (hbits.trans (le_mul_of_one_le_left hX hd'))
    _ = 289 * (D : ℝ) ^ 2 * X := by ring
    _ ≤ 289 * (C * Real.log H) ^ 2 * X := by gcongr
    _ = _ := by unfold X; ring

theorem Compresses.lists (h : Compresses F) : Compression (Realizes F) := by
  have ht : Tendsto listBits atTop atTop :=
    tendsto_atTop_mono (fun w => show w ≤ listBits w by
      unfold listBits
      have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      nlinarith) tendsto_id
  intro η hη
  obtain ⟨γ, hγ, h⟩ := h η hη
  refine ⟨γ, hγ, fun κ hκ => ?_⟩
  filter_upwards [ht.eventually (h κ hκ)] with w hw t m ht' hreal hm
  obtain ⟨v, hv, rfl⟩ := hreal
  specialize hw _ _ _ v hv
  simp only [wd_lists, wd, add_zero] at hw
  obtain ⟨d, m', hd, hd', ⟨v', hv', heq⟩, hc⟩ :=
    hw (Nat.le_mul_of_pos_left _ ht') hm
  refine ⟨d, m', hd, hd', ⟨v', hv'.power_lists, ?_⟩, ?_⟩
  · simpa only [wd_lists, wd, add_zero, Nat.mul_left_comm, Nat.mul_assoc] using heq
  · simpa only [Nat.cast_mul] using hc

theorem compresses_of_stages {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (sort : Lookup.Sorting F p) (reduce : ArityReduction F) : Compresses F := by
  obtain ⟨A, hA, lookup⟩ := Lookup.lookup_network hp.le sort
  have hρ : 0 < p - 1 := by linarith
  intro η hη
  obtain ⟨γ, δ, β, hγ, hd, hd', hb, hb', h⟩ := Shaving.shave hρ (by linarith) hη
  obtain ⟨α, hα, step⟩ := reduce δ β hd hd' hb hb'
  obtain ⟨a, J, ha, ha', hJ, hmax, h⟩ := h α hα
  refine ⟨γ, hγ, fun κ hκ => ?_⟩
  obtain ⟨ξ, hξ, h⟩ := h κ hκ
  obtain ⟨C, hC, red⟩ := step a J ha ha' hJ hmax ξ hξ
  filter_upwards [red, h (289 * A * C ^ 2) (by positivity)] with n hn hh x y k v hv
  dsimp only
  intro he hm
  obtain ⟨K, _, _, _, B, hdeg, hstep⟩ := hn
  let e := wd x + wd y
  let k' := fun a b => algebraMap F K (k a b)
  let R := fun j d s u => Labeled (power k' d) (B j) s u
  apply hh (v + e) e (PowerSize k) R he hm
  · exact ⟨1 * v, hv.power 1, by simp [e]⟩
  · obtain ⟨s, hs, hw⟩ := ((hv.map (algebraMap F K)).power 1).wide
    refine ⟨s, 3, ⟨∅, by simp, ?_⟩, by omega, le_rfl⟩
    simpa only [Finset.coe_empty] using hw
  · exact stages hstep k'
  · intro d s u _ hnet
    obtain ⟨L, _, hw⟩ := hnet
    have hw' : d * e ≤ s := by
      simpa only [wd_copies, ← Nat.mul_add] using hw.width
    obtain ⟨v₁, h₁, cost₁⟩ := lookup K inferInstance inferInstance u _ _ _ _ s hw
    have hr := h₁.rewire (Rewire.joinCopies x d (2 ^ u)) (Rewire.joinCopies y d (2 ^ u))
      (power_join k' d (2 ^ u))
    rw [show power k' (d * 2 ^ u) = _ from map_power (algebraMap F K) k _] at hr
    obtain ⟨v₂, h₂, cost₂⟩ := hr.descend
    exact ⟨v₂ + d * 2 ^ u * e, ⟨v₂, h₂, rfl⟩,
      finish_cost hA hρ.le Module.finrank_pos hdeg hw' cost₁ cost₂⟩

end OAI.LinearAlgebra.MatrixExponent
end
end
