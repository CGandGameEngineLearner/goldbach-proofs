import Conjectures.Bsd.ShaAvTapeP457SolProfHn.DigitsCore

/-!
Port of `Tape/{VerticalStep, VerticalBars, VerticalPatch, Charts, Win, Red}` and
`Bundle/Tower/{BaseProfile, Part, SurjAdd}` for `L-bsd-sha-av-tape-p457-sol-prof-hn`.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvTapeV1
open Conjectures.Bsd.ShaAvImpossibleV1.Tape (subPart)

/-! ## Tower helpers (Part, SurjAdd, BaseProfile, Lift) -/

section TowerHelpers
open Stage Stage.Obj Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}

theorem sub_mem_part {U : T.Sub} {L K : T.Lat} {x : T} :
    x ∈ subPart U L K ↔ ∃ y, (y ∈ L ∧ y ∈ U) ∧ ∃ z ∈ K, y + z = x :=
  AddSubgroup.mem_sup

theorem sub_mem_part_of_mem {U : T.Sub} {L K : T.Lat} {x : T} (hl : x ∈ L) (hu : x ∈ U) :
    x ∈ subPart U L K :=
  sub_mem_part.mpr ⟨_, ⟨hl, hu⟩, _, K.zero_mem, add_zero _⟩

theorem sub_le_part (U : T.Sub) (L K : T.Lat) : K ≤ subPart U L K :=
  Lat.sg_le_sg.mp le_sup_right

theorem sub_part_le (U : T.Sub) {L K : T.Lat} (h : K ≤ L) : subPart U L K ≤ L :=
  Lat.sg_le_sg.mp (sup_le inf_le_left h)

theorem sub_part_mono {U V : T.Sub} {L L' K K' : T.Lat}
    (h : U ≤ V) (hl : L ≤ L') (hk : K ≤ K') :
    subPart U L K ≤ subPart V L' K' :=
  Lat.sg_le_sg.mp (sup_le_sup (inf_le_inf hl h) hk)

theorem sub_part_down (U : T.Sub) (L K : T.Lat) (s : ℝ) :
    subPart U (L.down s) (K.down s) = (subPart U L K).down s := by
  apply Tower.Lat.ext
  intro x
  obtain ⟨x, rfl⟩ := (T.roll s).surjective x
  rw [Lat.roll_mem_down, sub_mem_part, sub_mem_part]
  constructor
  · rintro ⟨y, ⟨hl, hu⟩, z, hz, e⟩
    obtain ⟨y', rfl⟩ := (T.roll s).surjective y
    obtain ⟨z', rfl⟩ := (T.roll s).surjective z
    exact ⟨y', ⟨Lat.roll_mem_down.mp hl, (Sub.roll_mem ..).mp hu⟩, z', Lat.roll_mem_down.mp hz,
      (T.roll s).injective (by rw [map_add, e])⟩
  · rintro ⟨y, ⟨hl, hu⟩, z, hz, e⟩
    exact ⟨T.roll s y, ⟨Lat.roll_mem_down.mpr hl, (Sub.roll_mem ..).mpr hu⟩,
      T.roll s z, Lat.roll_mem_down.mpr hz, by rw [← map_add, e]⟩

theorem sub_move_down (U : T.Sub) (d : ℝ) (L : T.Lat) (s : ℝ) :
    subPart U (L.down s) ((L.down s).down d) = (subPart U L (L.down d)).down s := by
  rw [← sub_part_down, Lat.down_down, Lat.down_down, add_comm]

theorem sub_subLat_part {W U : T.Sub} {L K : T.Lat} (hu : W ≤ U) (h : K ≤ L) :
    W.subLat (subPart U L K) = W.subLat L :=
  le_antisymm (W.subLat_mono (sub_part_le U h))
    (fun x hl => sub_mem_part_of_mem hl (hu x.property))

theorem sub_idx_part_zero {W U : T.Sub} {L K : T.Lat} (hu : W ≤ U) (h : K ≤ L) :
    W.idx L (subPart U L K) = 0 := by
  rw [← Sub.idx_subLat, sub_subLat_part hu h, Lat.idx_self]

theorem sub_cut_part_top {U V : T.Sub} (hu : U ≤ V) (L K : T.Lat) :
    V.cut (subPart U L K) K = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨⟨x, hx⟩, rfl⟩ := (subPart U L K).cls_surj K x
  obtain ⟨y, ⟨hl, hy⟩, z, hz, rfl⟩ := sub_mem_part.mp hx
  refine Sub.mem_cut.mpr ⟨⟨y, sub_mem_part_of_mem hl hy⟩, hu hy, ?_⟩
  rw [eq_comm, Lat.cls_eq_cls]
  simpa

theorem sub_idx_part_gain {U V : T.Sub} {L K : T.Lat} (hu : U ≤ V) (h : K ≤ L) :
    V.idx (subPart U L K) K = U.idx L K := by
  rw [← U.idx_add L (subPart U L K), sub_idx_part_zero le_rfl h, zero_add,
    Sub.idx_of_le _ (sub_le_part ..), Sub.idx_of_le _ (sub_le_part ..),
    sub_cut_part_top hu, sub_cut_part_top le_rfl]

theorem sub_idx_part {U V : T.Sub} {L K : T.Lat} (hu : U ≤ V) (h : K ≤ L) :
    V.idx L (subPart U L K) = V.idx L K - U.idx L K := by
  rw [← sub_idx_part_gain hu h, eq_sub_iff_add_eq, Sub.idx_add]

theorem sub_idx_move {U V : T.Sub} (hu : U ≤ V) {d : ℝ} (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (subPart U L (L.down d)) = (V.rank - U.rank) * d := by
  rw [sub_idx_part hu (L.down_le hd), Sub.idx_down, Sub.idx_down, sub_mul]

theorem sub_idx_move_le {W U V : T.Sub} (hu : W ≤ U) (hv : W ≤ V) {d : ℝ} (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (subPart U L (L.down d)) ≤ (V.rank - W.rank) * d := by
  rw [← sub_idx_move hv hd L]
  exact V.idx_anti_right _ (sub_part_mono hu le_rfl le_rfl)

theorem sub_eq_of_rank [H.Strict] {U V : T.Sub} (h : U ≤ V) (r : V.rank = U.rank) : U = V :=
  Sub.eq_of_rank h r.le

theorem hom_carries_move {S : Tower M} {f : Tower.Hom T S} {U : T.Sub} {V : S.Sub}
    {L : T.Lat} {L' : S.Lat} (h : f.Carries U V) (d : ℝ) (hl : f.Sends L L') :
    f.Sends (subPart U L (L.down d)) (subPart V L' (L'.down d)) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := sub_mem_part.mp hx
  exact sub_mem_part.mpr ⟨_, ⟨hl hy.1, h hy.2⟩, _, hl.down d hz, (map_add f ..).symm⟩

theorem tower_eq_of_see {a : ℝ} {x y : T} (hx : x ∈ T.suf a) (hy : y ∈ T.suf a)
    (e : ∀ b, T.see a b ⟨x, hx⟩ = T.see a b ⟨y, hy⟩) : x = y :=
  T.frame.ext_of_mem hx hy e

theorem tower_liftToSuf (X : H.Obj) {a : ℝ} (f : ∀ b, Hom X (T.bar a b))
    (compat : ∀ {b d} (h : d ≤ b) (x), T.trim le_rfl h (f b x) = f d x) :
    ∃ p : X →+ T.suf a, ∀ b x, T.see a b (p x) = f b x := by
  have lift (x : X) : ∃ y, ∀ b, T.see a b y = f b x :=
    T.frame.reconstruct (fun b => f b x) (fun h => compat h x)
  choose p hp using lift
  have e {x y : T.suf a} (h : ∀ b, T.see a b x = T.see a b y) : x = y :=
    Subtype.ext (tower_eq_of_see x.property y.property h)
  refine ⟨⟨⟨p, e (fun b => ?_)⟩, fun _ _ => e (fun b => ?_)⟩, fun b x => hp x b⟩
  all_goals simp [hp]

private theorem lat_complete (L : T.Lat) (x : ℕ → T)
    (hx : ∀ n : ℕ, x (n + 1) - x n ∈ L.down n) :
    ∃ y, ∀ n : ℕ, y - x n ∈ L.down n := by
  obtain ⟨d, h⟩ := (L.ev_down_le (T.tail 0)).exists
  obtain ⟨z, hz⟩ := Lat.complete_of_small
    ((L.down d).down_anti.comp_monotone (show Monotone ((↑) : ℕ → ℝ) by
      intro a b hab; exact_mod_cast hab))
    (fun n => by simpa [Lat.tail_down] using Lat.down_mono (n : ℝ) h)
    (fun n => T.roll d (x n)) (fun n => by
      rw [Function.comp_apply, ← map_sub, Lat.down_down, add_comm, ← Lat.down_down,
        Lat.roll_mem_down]
      exact hx n)
  obtain ⟨y, rfl⟩ := (T.roll d).surjective z
  exact ⟨y, fun n => by
    rw [← Lat.roll_mem_down (s := d), map_sub, Lat.down_down, add_comm, ← Lat.down_down]
    exact hz n⟩

theorem sub_sg_eq_sup [H.Full] (R : T.Lat) {X Y Z : T.Sub} (ha : X ≤ Z) (hb : Y ≤ Z)
    (h : Z.cut R (R.down 1) ≤ X.cut R (R.down 1) ⊔ Y.cut R (R.down 1)) :
    R.sg ⊓ Z.sg = R.sg ⊓ X.sg ⊔ R.sg ⊓ Y.sg := by
  let f : Tower.Hom (X.sub.prod Y.sub) Z.sub :=
    (X.incl.comp (Tower.fst ..) + Y.incl.comp (Tower.snd ..)).restrict Z fun p =>
      Z.sg.add_mem (ha p.1.property) (hb p.2.property)
  let L := (X.subLat R).prod (Y.subLat R)
  have hf : f.Sends L (Z.subLat R) := fun _ hp => R.add_mem hp.1 hp.2
  have hstep : ∀ y ∈ Z.subLat R, ∃ x ∈ L, y - f x ∈ (Z.subLat R).down 1 := by
    intro z hz
    obtain ⟨_, hx, _, hy, e⟩ := Cut.mem_sup.mp (h (Sub.mem_cut.mpr ⟨⟨z.val, hz⟩, z.property, rfl⟩))
    obtain ⟨x, kx, rfl⟩ := Sub.mem_cut.mp hx
    obtain ⟨y, ky, rfl⟩ := Sub.mem_cut.mp hy
    refine ⟨(⟨_, kx⟩, ⟨_, ky⟩), ⟨x.property, y.property⟩, ?_⟩
    rw [← Sub.subLat_down]
    rw [← map_add] at e
    exact (R.cls_eq_cls ..).mp e.symm
  -- Direct completeness lift (from Bundle/Tower/Dense.lean)
  have lift_all : ∀ y ∈ Z.subLat R, ∃ x ∈ L, f x = y := by
    intro y hy
    let Q (n : ℕ) := {x : X.sub.prod Y.sub // x ∈ L ∧ y - f x ∈ (Z.subLat R).down n}
    have st (n : ℕ) (x : Q n) : ∃ z : Q (n + 1), z.val - x.val ∈ L.down n := by
      obtain ⟨u, hu, e⟩ := Lat.mem_down.mp x.property.2
      obtain ⟨a, ha', k⟩ := hstep u hu
      have a' : (X.sub.prod Y.sub).roll n a ∈ L.down n := Lat.roll_mem_down.mpr ha'
      refine ⟨⟨x.val + (X.sub.prod Y.sub).roll n a, L.add_mem x.property.1
        (L.down_le (Nat.cast_nonneg n) a'), ?_⟩, by simpa using a'⟩
      rw [map_add, ← sub_sub, ← e, f.map_roll, ← map_sub,
        Nat.cast_add, Nat.cast_one, add_comm, ← Lat.down_down, Lat.roll_mem_down]
      exact k
    choose g hg using st
    let x (n : ℕ) : Q n := Nat.rec (motive := Q) ⟨0, L.zero_mem, by simpa [Lat.down_zero] using hy⟩ g n
    obtain ⟨z, hz⟩ := lat_complete L (fun n => (x n).val) (fun n => hg n (x n))
    have z0 : z - (x 0).val ∈ L := by simpa [Lat.down_zero] using hz 0
    refine ⟨z, by simpa using L.add_mem z0 (x 0).property.1, ?_⟩
    apply sub_eq_zero.mp
    apply (Z.subLat R).sep_down
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt a
    apply (Z.subLat R).down_anti hn.le
    simpa [sub_sub_sub_cancel_left] using ((Z.subLat R).down n).sub_mem (hf.down _ (hz n)) (x n).property.2
  refine le_antisymm ?_ (sup_le (inf_le_inf le_rfl ha) (inf_le_inf le_rfl hb))
  intro z hz
  obtain ⟨⟨x, y⟩, hp, e⟩ := lift_all ⟨z, hz.2⟩ hz.1
  exact AddSubgroup.mem_sup.mpr
    ⟨_, ⟨hp.1, x.property⟩, _, ⟨hp.2, y.property⟩, congrArg Z.incl e⟩

structure MyBaseProfile {u : ℝ} {hu : 0 < u} {T0 : Tower (H.trivialMotion u hu)}
    (R : T0.Lat) where
  C (d : ℝ) : (R.window (R.down d)).Cut
  slope : ℝ
  len_C {d} (hd : 0 ≤ d) : len (C d) = d * slope
  right {a b} (h : a ≤ b) : (Lat.trim le_rfl (R.down_anti h)).map (C b) = C a
  suffix_mem {d s} (hd : 0 ≤ d) (hs : 0 ≤ s) (x : R.sg)
      (hx : R.cls (R.down d) x ∈ C d) :
    R.cls (R.down (d + s)) ⟨T0.roll s x, R.rolls hs x.property⟩ ∈ C (d + s)

theorem myBaseProfile_exists_sub [H.Full] {u : ℝ} {hu : 0 < u}
    {T0 : Tower (H.trivialMotion u hu)} {R : T0.Lat} (P : MyBaseProfile R) :
    ∃ U : T0.Sub, ∀ d, U.cut R (R.down d) = P.C d := by
  have shift_le (a b : ℝ) : (R.down (b - a)).down a ≤ R.down b := by
    rw [Lat.down_down, sub_add_cancel]
  let shift (a b : ℝ) : Hom (R.window (R.down (b - a))) ((R.down a).window (R.down b)) :=
    ⟨_, Lat.semi_shiftWin a (le_refl (R.down a)) (shift_le a b)⟩
  have shift_inj (a b : ℝ) : Injective (shift a b) :=
    (Lat.trim_inj (le_refl (R.down a)) (shift_le a b)
      (by rw [Lat.down_down, sub_add_cancel]; exact inf_le_right)).comp
      (R.rollWin (R.down (b - a)) a).injective
  have shift_cls (a b : ℝ) (x : R.sg) :
      shift a b (R.cls (R.down (b - a)) x) =
        (R.down a).cls (R.down b) ⟨T0.roll a x, Lat.roll_mem_down.mpr x.property⟩ :=
    Lat.shiftWin_cls a le_rfl (shift_le a b) x
  let image (a b : ℝ) := (shift a b).map (P.C (b - a))
  have len_image {a b : ℝ} (h : a ≤ b) : len (image a b) = (b - a) * P.slope := by
    change len ((shift a b).map (P.C (b - a))) = _
    rw [Hom.len_map_of_injective (shift_inj a b), P.len_C (sub_nonneg.mpr h)]
  have roll_mem (a b : ℝ) (x : R.sg) :
      (R.down a).cls (R.down b) ⟨T0.roll a x, Lat.roll_mem_down.mpr x.property⟩ ∈ image a b ↔
        R.cls (R.down (b - a)) x ∈ P.C (b - a) := by
    rw [← shift_cls a b x]
    change _ ∈ (shift a b).map (P.C (b - a)) ↔ _
    rw [← Hom.mem_comap, Hom.comap_map_of_injective (shift_inj a b)]
  have right_image (a : ℝ) {c b : ℝ} (h : c ≤ b) :
      (Lat.trim le_rfl (R.down_anti h)).map (image a b) = image a c := by
    change (Lat.trim le_rfl (R.down_anti h)).map ((shift a b).map (P.C (b - a))) =
      (shift a c).map (P.C (c - a))
    rw [← P.right (sub_le_sub_right h a), ← Hom.comp_map, ← Hom.comp_map]
    congr 1
    apply Stage.Obj.Hom.ext
    intro z
    obtain ⟨x, rfl⟩ := R.cls_surj _ z
    rw [Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply, shift_cls, Lat.trim_cls, Lat.trim_cls, shift_cls]
  have left_le {c a b : ℝ} (h : c ≤ a) (hab : a ≤ b) :
      image a b ≤ (Lat.trim (R.down_anti h) le_rfl).comap (image c b) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Hom.mem_map.mp hz
    obtain ⟨x, rfl⟩ := R.cls_surj _ y
    rw [Hom.mem_comap, shift_cls, Lat.trim_cls]
    have hs := sub_nonneg.mpr h
    have e := P.suffix_mem (sub_nonneg.mpr hab) hs x hy
    rw [show b - a + (a - c) = b - c by ring] at e
    have k := (roll_mem c b ⟨T0.roll (a - c) x, R.rolls hs x.property⟩).mpr e
    convert k using 1
    congr 2
    dsimp
    rw [roll_roll, sub_add_cancel]
  have left_image {c a : ℝ} (h : c ≤ a) (b : ℝ) :
      (Lat.trim (R.down_anti h) le_rfl).comap (image c b) = image a b := by
    rcases le_total b a with e | hab
    · apply Cut.ext
      intro z
      obtain ⟨x, rfl⟩ := (R.down a).cls_surj _ z
      rw [(Lat.cls_eq_zero ..).mpr (R.down_anti e x.property)]
      exact iff_of_true (Cut.zero_mem _) (Cut.zero_mem _)
    symm
    have le := left_le h hab
    refine eq_of_len_eq le ((len_mono le).antisymm ?_)
    let f := Lat.trim (R.down_anti h) (le_refl (R.down b))
    let g := Lat.trim (le_refl (R.down c)) (R.down_anti hab)
    have fg : f.range ≤ g.ker := by
      intro z hz
      obtain ⟨y, rfl⟩ := Hom.mem_range.mp hz
      obtain ⟨x, rfl⟩ := (R.down a).cls_surj _ y
      unfold f g
      rw [Hom.mem_ker, Lat.trim_cls, Lat.trim_cls, Lat.cls_eq_zero]
      exact x.property
    rw [← Hom.len_map_of_injective (f := f) (Lat.trim_inj _ _ inf_le_right) (f.comap _),
      Hom.map_comap, inf_comm]
    refine (len_mono (inf_le_inf_left _ fg)).trans ?_
    have e := g.rank (image c b)
    unfold g at e
    rw [right_image _ hab, len_image h, len_image (h.trans hab)] at e
    rw [len_image hab]
    unfold g
    linarith
  let prof : Profile R :=
    { C := image
      right := fun a _ _ h => right_image a h
      left := fun {c a} h b => left_image h b }
  have good_roll (x : R.sg) (a : ℝ) :
      prof.Good (T0.roll a x) ↔ ∀ d, R.cls (R.down d) x ∈ P.C d := by
    constructor
    · intro h d
      have k : (R.down a).cls (R.down (d + a)) ⟨T0.roll a x, Lat.roll_mem_down.mpr x.property⟩ ∈
          image a (d + a) := h a (Lat.roll_mem_down.mpr x.property) (d + a)
      have k' := (roll_mem a (d + a) x).mp k
      rwa [add_sub_cancel_right] at k'
    · intro h
      exact Profile.good_of_one _ _ (Lat.roll_mem_down.mpr x.property) fun b => by
        change _ ∈ image a b
        exact (roll_mem a b x).mpr (h _)
  have good_stable (s : ℝ) {z : T0} (h : prof.Good z) : prof.Good (T0.roll s z) := by
    obtain ⟨a, ha⟩ := (R.ev_mem_down z).exists
    obtain ⟨x, rfl⟩ := (T0.roll a).surjective z
    rw [roll_roll]
    let y : R.sg := ⟨x, Lat.roll_mem_down.mp ha⟩
    exact (good_roll y _).mpr ((good_roll y a).mp h)
  let G := prof.realize
  let U : T0.Sub := ⟨G.sg, G.adm, G.closed, fun s _ h => good_stable s h⟩
  refine ⟨U, fun d => ?_⟩
  change G.cut _ _ = _
  apply Cut.ext
  intro z
  obtain ⟨x, rfl⟩ := R.cls_surj _ z
  have e := roll_mem 0 d x
  rw [show image 0 d = G.cut (R.down 0) (R.down d) from (prof.realize_cut ..).symm, sub_zero] at e
  have e' : ∀ (h : (x.val : T0) ∈ R.down 0),
      (R.down 0).cls (R.down d) ⟨_, h⟩ ∈ G.cut (R.down 0) (R.down d) ↔
        R.cls (R.down d) x ∈ P.C d := fun _ => by simpa [Tower.roll_zero] using e
  rw [Lat.down_zero] at e'
  exact e' x.property

end TowerHelpers

/-! ## Vertical steps, bars, and charts (`VerticalStep`, `VerticalBars`, `VerticalPatch`, `Charts`) -/

section VertCharts
open Stage.Obj Tower

variable {D : Script} (S : Square D)

def sqVstep (q : Nat.Primes) (m n s : ℝ) : Hom (S.V m).obj (S.V n).obj :=
  (sqLowAct S q n (scriptPow D q s)).comp (sqLow S q n m)

theorem sq_vstep_zero (q : Nat.Primes) (m n : ℝ) : sqVstep S q m n 0 = sqLow S q n m := by
  rw [sqVstep, script_pow_zero, sqLowAct_one]
  rfl

theorem sq_vstep_low (q : Nat.Primes) {s m n : ℝ} (hs : 0 ≤ s) (h : n ≤ m + s) (w : ℝ) :
    (sqVstep S q m n s).comp (sqLow S q m w) = sqVstep S q w n s := by
  rcases le_total n 0 with hn | hn
  · exact Stage.Obj.Hom.ext fun _ => (cab_subsingleton_V S.toCabinet hn).elim ..
  unfold sqVstep
  rcases le_total n s with e | e
  · rw [sqLowAct_pow_long S q hn e]; exact Stage.Obj.Hom.ext fun _ => rfl
  rw [sqLowAct_pow S q (sub_nonneg.mpr e) hs (sub_add_cancel n s)]
  have nm : n - s ≤ m := by linarith
  have nn : n - s ≤ n := by linarith
  rw [Hom.assoc _ _ (sqLow S q n m), Hom.assoc _ _ (sqLow S q n w),
    sqLow_low S q nn, sqLow_low S q nn, Hom.assoc, sqLow_low S q nm]

theorem sq_vstep_lowAct (q : Nat.Primes) {s m n : ℝ} (hs : 0 ≤ s) (h : n ≤ m + s)
    {f : D.R} (hf : Op.Good D.n f) :
    (sqVstep S q m n s).comp (sqLowAct S q m f) = (sqLowAct S q n f).comp (sqVstep S q m n s) := by
  rw [sqLowAct_eq S q m hf le_rfl, ← Hom.assoc, sq_vstep_low S q hs h, sqVstep, sqVstep,
    Hom.assoc, sqLow_send S q n hf le_rfl]
  have c : (sqLowAct S q n (scriptPow D q s)).comp (sqLowAct S q n f) =
      (sqLowAct S q n f).comp (sqLowAct S q n (scriptPow D q s)) :=
    (sqLowAct_commute S q n (op_good_qpow q hs).1 hf
      (script_scalar_commute (script_scalar_pow D q s) f)).eq
  rw [← Hom.assoc, c, Hom.assoc]

theorem sq_vstep_spot {q : Nat.Primes} (v : VPlace D.K q) {s m n : ℝ}
    (hs : 0 ≤ s) (h : n ≤ m + s) :
    (sqVstep S q m n s).comp (sqSpot S v m) = (sqSpot S v n).comp (sqVstep S q m n s) := by
  rw [← sq_spot_long S v (le_max_left m n), ← sq_spot_long S v (le_max_right m n),
    sq_vstep_lowAct S q hs h (script_spotGood v (max m n))]

theorem sq_vstep_comp (q : Nat.Primes) {s t k m n : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : n ≤ m + t) :
    (sqVstep S q m n t).comp (sqVstep S q k m s) = sqVstep S q k n (s + t) := by
  nth_rw 2 [sqVstep]
  rw [← Hom.assoc, sq_vstep_lowAct S q ht h (f := scriptPow D q s) (op_good_qpow q hs).1,
    Hom.assoc, sq_vstep_low S q ht h, sqVstep, ← Hom.assoc,
    sqVstep, script_pow_add, sqLowAct_mul S q n (f := scriptPow D q s) (g := scriptPow D q t)
      (op_good_qpow q hs).1 (op_good_qpow q ht).1]
  rfl

theorem sq_vstep_full (q : Nat.Primes) {s m n : ℝ} (hs : 0 ≤ s) (h : n = m + s) :
    sqVstep S q m n s = S.send (scriptPow D q s) m n := by
  rw [sqVstep, ← sqLow_send S q n (f := scriptPow D q s) (op_good_qpow q hs).1
    (script_wc_pow q hs h.ge), sqLow_self]
  rfl

theorem sq_vstep_exact (q : Nat.Primes) {s m n : ℝ} (hs : 0 ≤ s) (h : n = m + s) :
    (sqVstep S q m n s).range = (sqLow S q s n).ker := by
  rw [sq_vstep_full S q hs h, sqLow_ker S q hs n, show n - s = m by linarith]

abbrev sqPiece {q : Nat.Primes} (v : VPlace D.K q) (m : ℝ) := (sqSpot S v m).range.sub

def sqOntoPiece {q : Nat.Primes} (v : VPlace D.K q) (m : ℝ) : Hom (S.V m).obj (sqPiece S v m) :=
  (sqSpot S v m).restrict _ le_rfl

theorem sq_surj_ontoPiece {q : Nat.Primes} (v : VPlace D.K q) (m : ℝ) :
    Surjective (sqOntoPiece S v m) := by
  intro y
  obtain ⟨x, hx⟩ := Hom.mem_range.mp y.property
  exact ⟨x, Subtype.ext hx⟩

theorem sq_spot_piece {q : Nat.Primes} (v : VPlace D.K q) {m : ℝ} (x : sqPiece S v m) :
    sqSpot S v m x.val = x.val := by
  obtain ⟨y, rfl⟩ := sq_surj_ontoPiece S v m x
  exact DFunLike.congr_fun (sq_spot_sq S v m) y

theorem sq_ontoPiece_val {q : Nat.Primes} (v : VPlace D.K q) {m : ℝ} (x : sqPiece S v m) :
    sqOntoPiece S v m x.val = x :=
  Subtype.ext (sq_spot_piece S v x)

def sqPieceHom {q : Nat.Primes} (v : VPlace D.K q) {m n : ℝ}
    (f : Hom (S.V m).obj (S.V n).obj) : Hom (sqPiece S v m) (sqPiece S v n) :=
  (sqOntoPiece S v n).comp (f.comp (sqSpot S v m).range.incl)

theorem sq_val_pieceHom {q : Nat.Primes} (v : VPlace D.K q) {m n : ℝ}
    {f : Hom (S.V m).obj (S.V n).obj}
    (h : f.comp (sqSpot S v m) = (sqSpot S v n).comp f) (x : sqPiece S v m) :
    (sqPieceHom S v f x).val = f x.val := by
  change ((sqSpot S v n).comp f) x.val = _
  rw [← h, Stage.Obj.Hom.comp_apply, sq_spot_piece]

theorem sq_pieceHom_onto {q : Nat.Primes} (v : VPlace D.K q) {m n : ℝ}
    {f : Hom (S.V m).obj (S.V n).obj}
    (h : f.comp (sqSpot S v m) = (sqSpot S v n).comp f) (x : (S.V m).obj) :
    sqPieceHom S v f (sqOntoPiece S v m x) = sqOntoPiece S v n (f x) := by
  apply Subtype.ext
  rw [sq_val_pieceHom S v h]
  exact DFunLike.congr_fun h x

theorem sq_pieceHom_exact {q : Nat.Primes} (v : VPlace D.K q) {k m n : ℝ}
    {f : Hom (S.V k).obj (S.V m).obj} {g : Hom (S.V m).obj (S.V n).obj}
    (hf : f.comp (sqSpot S v k) = (sqSpot S v m).comp f)
    (hg : g.comp (sqSpot S v m) = (sqSpot S v n).comp g) (h : f.range = g.ker) :
    (sqPieceHom S v f).range = (sqPieceHom S v g).ker := by
  apply Cut.ext; intro y
  rw [Hom.mem_range, Hom.mem_ker, ← Subtype.val_injective.eq_iff, sq_val_pieceHom S v hg]
  change _ ↔ g y.val = 0
  rw [← Hom.mem_ker, ← h, Hom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, (sq_val_pieceHom S v hf x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, (sq_pieceHom_onto S v hf x).trans (by rw [hx, sq_ontoPiece_val])⟩

def sqVshift (v : AllVPlace D.K) (s a b c d : ℝ) :
    Hom (sqPiece S v.2 (b - a)) (sqPiece S v.2 (d - c)) :=
  sqPieceHom S v.2 (sqVstep S v.1 (b - a) (d - c) (a + s - c))

theorem sq_val_vshift (v : AllVPlace D.K) {s a b c d : ℝ}
    (ha : c ≤ a + s) (hb : d ≤ b + s) (x : sqPiece S v.2 (b - a)) :
    (sqVshift S v s a b c d x).val = sqVstep S v.1 (b - a) (d - c) (a + s - c) x.val :=
  sq_val_pieceHom S v.2 (sq_vstep_spot S v.2 (by linarith) (by linarith)) x

theorem sq_vshift_low (v : AllVPlace D.K) (a b d : ℝ) :
    sqVshift S v 0 a b a d = sqPieceHom S v.2 (sqLow S v.1 (d - a) (b - a)) := by
  rw [sqVshift, add_zero, sub_self, sq_vstep_zero]

theorem sq_val_vshift_low (v : AllVPlace D.K) (a : ℝ) {b d : ℝ} (h : d ≤ b)
    (x : sqPiece S v.2 (b - a)) :
    (sqVshift S v 0 a b a d x).val = sqLow S v.1 (d - a) (b - a) x.val := by
  rw [sq_val_vshift S v (by linarith) (by linarith), add_zero, sub_self, sq_vstep_zero]

def sqVbars (v : AllVPlace D.K) : Tower.Bars (S.vertMotion v) where
  bar a b := sqPiece S v.2 (b - a)
  trim _ _ := sqVshift S v 0 _ _ _ _
  trim_self x := by
    apply Subtype.ext
    rw [sq_val_vshift_low S v _ le_rfl, sqLow_self]; rfl
  inj {a b c} h := by
    intro x y e
    apply Subtype.ext
    have p := congrArg Subtype.val e
    have hc : c ≤ a + 0 := by simpa
    have hb : b ≤ b + 0 := by simp
    have hs := sub_nonneg.mpr hc
    rw [sq_val_vshift S v hc hb, sq_val_vshift S v hc hb,
      sq_vstep_full S v.1 hs (by ring)] at p
    exact cab_send_pow_inj S.toCabinet v.1 hs (by linarith) p
  surj {a b d} h := by
    rw [sq_vshift_low]
    intro y
    have hd : d - a ≤ b - a := by linarith
    obtain ⟨y, rfl⟩ := sq_surj_ontoPiece S v.2 _ y
    obtain ⟨x, rfl⟩ := sqLow_surjective S v.1 hd y
    exact ⟨_, sq_pieceHom_onto S v.2 (sq_low_spot S v.2 hd) x⟩
  exact {a b c} h k := by
    rw [sq_vshift_low, sqVshift, add_zero]
    have hs : 0 ≤ b - a := by linarith
    exact sq_pieceHom_exact S v.2 (sq_vstep_spot S v.2 hs (by linarith))
      (sq_low_spot S v.2 (by linarith)) (sq_vstep_exact S v.1 hs (by ring))
  shift s _ _ _ _ _ _ := sqVshift S v s _ _ _ _
  semi_shift _ _ _ _ _ _ _ := (sqVshift ..).isHom
  shift_zero _ _ _ := rfl
  shift_shift s t {a b c d e f} ha hb hc hd x := by
    apply Subtype.ext
    rw [sq_val_vshift S v hc hd, sq_val_vshift S v ha hb,
      sq_val_vshift S v (by linarith) (by linarith), ← Stage.Obj.Hom.comp_apply,
      sq_vstep_comp S v.1 (sub_nonneg.mpr ha) (sub_nonneg.mpr hc) (by linarith),
      show a + s - c + (c + t - e) = a + (s + t) - e by ring]

abbrev sqVtower (v : AllVPlace D.K) : Tower (S.vertMotion v) := (sqVbars S v).tower

def sqVread (v : AllVPlace D.K) (d w : ℝ) : Hom (S.V w).obj ((sqVtower S v).bar 0 d) :=
  (sqOntoPiece S v.2 (d - 0)).comp (sqLow S v.1 (d - 0) w)

theorem sq_vread_low (v : AllVPlace D.K) (d w : ℝ) (x : (S.V w).obj) :
    sqVread S v d d (sqLow S v.1 d w x) = sqVread S v d w x := by
  change ((sqOntoPiece S v.2 (d - 0)).comp (sqLow S v.1 (d - 0) d)) (sqLow S v.1 d w x) =
    ((sqOntoPiece S v.2 (d - 0)).comp (sqLow S v.1 (d - 0) w)) x
  rw [← Stage.Obj.Hom.comp_apply, Hom.assoc, sqLow_low S v.1 (show d - 0 ≤ d by simp)]

theorem sq_surj_vread (v : AllVPlace D.K) (d : ℝ) : Surjective (sqVread S v d d) :=
  (sq_surj_ontoPiece S v.2 (d - 0)).comp (sqLow_surjective S v.1 (by simp))

theorem sq_ker_vread (v : AllVPlace D.K) (d : ℝ) :
    (sqVread S v d d).ker = (sqSpot S v.2 d).ker := by
  have k (e : ℝ) (he : e = d) :
      ((sqOntoPiece S v.2 e).comp (sqLow S v.1 e d)).ker = (sqSpot S v.2 d).ker := by
    subst e
    rw [sqLow_self]
    apply Cut.ext; intro x
    rw [Hom.mem_ker, Hom.mem_ker, ← Subtype.val_injective.eq_iff]
    rfl
  exact k (d - 0) (sub_zero d)

theorem sq_trim_vread (v : AllVPlace D.K) {d b : ℝ} (h : d ≤ b) (w : ℝ) (x : (S.V w).obj) :
    (sqVtower S v).trim le_rfl h (sqVread S v b w x) = sqVread S v d w x := by
  rw [Tower.Bars.tower_trim]
  change sqVshift S v 0 0 b 0 d ((sqOntoPiece _ _ _) _) = (sqOntoPiece _ _ _) _
  have hd : d - 0 ≤ b - 0 := by linarith
  rw [sq_vshift_low, sq_pieceHom_onto S v.2 (sq_low_spot S v.2 hd)]
  exact congrArg _ (DFunLike.congr_fun (sqLow_low S v.1 hd w) x)

def sqVbarOp (v : AllVPlace D.K) (f : D.R) (a b : ℝ) :
    Hom ((sqVtower S v).bar a b) ((sqVtower S v).bar a b) :=
  sqPieceHom S v.2 (sqLowAct S v.1 (b - a) f)

theorem sq_val_vbarOp (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) (a b : ℝ)
    (x : sqPiece S v.2 (b - a)) :
    (sqVbarOp S v f a b x).val = sqLowAct S v.1 (b - a) f x.val :=
  sq_val_pieceHom S v.2 (sq_spot_commute S v.2 (b - a) hf).symm.eq x

theorem sq_vbarOp_read (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) (d : ℝ)
    {w w' : ℝ} (h : w + Op.cost D.n f ≤ w') (x : (S.V w).obj) :
    sqVbarOp S v f 0 d (sqVread S v d w x) = sqVread S v d w' (S.send f w w' x) := by
  have p := sq_pieceHom_onto S v.2 (sq_spot_commute S v.2 (d - 0) hf).symm.eq
    (sqLow S v.1 (d - 0) w x)
  rw [← Stage.Obj.Hom.comp_apply (sqLowAct ..), ← sqLow_send S v.1 (d - 0) hf h] at p
  exact p

theorem sq_vbarOp_shift (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) (s : ℝ)
    {a b c d : ℝ} (ha : c ≤ a + s) (hb : d ≤ b + s) (x : (sqVtower S v).bar a b) :
    sqVbarOp S v f c d ((sqVtower S v).bars.shift s ha hb x) =
      (sqVtower S v).bars.shift s ha hb (sqVbarOp S v f a b x) := by
  rw [Tower.Bars.tower_shift]
  apply Subtype.ext
  change (sqVbarOp S v f c d (sqVshift S v s a b c d x)).val =
    (sqVshift S v s a b c d (sqVbarOp S v f a b x)).val
  erw [sq_val_vbarOp S v hf, sq_val_vshift S v ha hb, sq_val_vshift S v ha hb,
    sq_val_vbarOp S v hf, ← Stage.Obj.Hom.comp_apply,
    ← sq_vstep_lowAct S v.1 (sub_nonneg.mpr ha) (by linarith) hf]
  rfl

theorem sq_shift_vread (v : AllVPlace D.K) {s : ℝ} (hs : 0 ≤ s) (d : ℝ)
    {w w' : ℝ} (h : w + s ≤ w') (x : (S.V w).obj) :
    (sqVtower S v).bars.shift s (by linarith) (by linarith) (sqVread S v d w x) =
      sqVread S v d w' (S.send (scriptPow D v.1 s) w w' x) := by
  rw [Tower.Bars.tower_shift,
    ← sq_vbarOp_read S v (f := scriptPow D v.1 s) (op_good_qpow v.1 hs).1 d
      (script_wc_pow v.1 hs h)]
  change sqVshift S v s 0 d 0 d _ = _
  rw [sqVshift, sqVstep, zero_add, sub_zero s, sqLow_self]
  rfl

/-- Chart package for a vertical tower assignment `(vert, put)`. -/
structure TapeCharts {S : Square D} (t : Tape S) where
  put_mem (v : AllVPlace D.K) (w : ℝ) (x : (S.V w).obj) : t.put v w x ∈ (t.vert v).suf 0
  proj (v : AllVPlace D.K) (d : ℝ) : Hom (S.V d).obj ((t.vert v).bar 0 d)
  surj (v : AllVPlace D.K) (d : ℝ) : Surjective (proj v d)
  ker (v : AllVPlace D.K) (d : ℝ) : (proj v d).ker = (sqSpot S v.2 d).ker
  see (v : AllVPlace D.K) (d w : ℝ) (x : (S.V w).obj) :
    (t.vert v).see 0 d ⟨t.put v w x, put_mem v w x⟩ = proj v d (sqLow S v.1 d w x)
  roll (v : AllVPlace D.K) {d : ℝ} (hd : 0 ≤ d) {w w' : ℝ} (hw : w + d ≤ w')
      (x : (S.V w).obj) :
    t.put v w' (S.send (scriptPow D v.1 d) w w' x) = (t.vert v).roll d (t.put v w x)
  op (v : AllVPlace D.K) : D.R → Tower.Hom (t.vert v) (t.vert v)
  sends (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) : (op v f).Sends 0 0
  action (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) {w w' : ℝ}
      (hw : w + Op.cost D.n f ≤ w') (x : (S.V w).obj) :
    t.put v w' (S.send f w w' x) = op v f (t.put v w x)

/-- Constructs `(vert, put)` together with a complete `TapeCharts` bundle. -/
theorem exists_vert_put_charts (t0 : Tape S) :
    ∃ (vert : ∀ v : AllVPlace D.K, Tower (S.vertMotion v))
      (put : ∀ (v : AllVPlace D.K) (w : ℝ), (S.V w).obj →+ vert v),
      Nonempty (TapeCharts ({ t0 with vert := vert, put := put } : Tape S)) := by
  choose put see using fun (v : AllVPlace D.K) (w : ℝ) =>
    tower_liftToSuf (T := sqVtower S v) (S.V w).obj (fun d => sqVread S v d w)
      (fun h => sq_trim_vread S v h w)
  have lift (v : AllVPlace D.K) (f : D.R) :
      ∃ g : Tower.Hom (sqVtower S v) (sqVtower S v),
        Op.Good D.n f → g.Sends 0 0 ∧
        ∀ {w w' : ℝ}, w + Op.cost D.n f ≤ w' → ∀ x,
          (put v w' (S.send f w w' x)).val = g (put v w x).val := by
    by_cases hf : Op.Good D.n f
    · obtain ⟨g, hg, he⟩ := (sqVtower S v).liftHom (sqVtower S v) (sqVbarOp S v f)
        (fun s => sq_vbarOp_shift S v hf s)
      refine ⟨g, fun _ => ⟨hg 0, fun {w w'} h x => ?_⟩⟩
      apply tower_eq_of_see (T := sqVtower S v) (put v w' _).property (hg 0 (put v w x).property)
      intro d
      change (sqVtower S v).see 0 d (put v w' _) = _
      rw [see, ← he 0 d (put v w x), see, sq_vbarOp_read S v hf d h]
    · exact ⟨0, fun h => (hf h).elim⟩
  choose op hop using lift
  refine ⟨sqVtower S, fun v w => ((sqVtower S v).suf 0).subtype.comp (put v w), ⟨{
    put_mem := fun v w x => (put v w x).property
    proj := fun v d => sqVread S v d d
    surj := fun v d => sq_surj_vread S v d
    ker := fun v d => sq_ker_vread S v d
    see := fun v d w x => (see v w d x).trans (sq_vread_low S v d w x).symm
    roll := fun v {s} hs {w w'} h x => by
      change (put v w' (S.send _ _ _ x)).val = (sqVtower S v).roll s (put v w x).val
      have ha : 0 ≤ 0 + s := by linarith
      apply tower_eq_of_see (T := sqVtower S v) (put v w' _).property
        ((sqVtower S v).anti ha ((sqVtower S v).roll_mem s (put v w x).property))
      intro d
      have hb : d ≤ d + s := by linarith
      change (sqVtower S v).see 0 d (put v w' _) = _
      rw [← (sqVtower S v).bars_shift_see s ha hb (put v w x), see, see,
        sq_shift_vread S v hs d h]
    op := op
    sends := fun v _ hf => (hop v _ hf).1
    action := fun v _ hf => (hop v _ hf).2
  }⟩⟩

end VertCharts

/-! ## Tape windows, probes, and vertical reductions (`Win`, `Red`, `VerticalOk`) -/

section WinAndRed
open Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S) (ch : TapeCharts t)

abbrev tBase (v : AllVPlace D.K) : (t.vert v).Lat := 0

theorem ch_op_sends (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) :
    (ch.op v f).Sends (tBase t v) (tBase t v) := ch.sends v hf

def tInlay (v : AllVPlace D.K) (w : ℝ) (x : (S.V w).obj) : (tBase t v).sg :=
  ⟨t.put v w x, ch.put_mem v w x⟩

theorem ch_put_send (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f)
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (x : (S.V w).obj) :
    t.put v w' (S.send f w w' x) = ch.op v f (t.put v w x) := ch.action v hf hw x

include ch in
theorem ch_put_pow (v : AllVPlace D.K) {s : ℝ} (hs : 0 ≤ s)
    {w w' : ℝ} (hw : w + s ≤ w') (x : (S.V w).obj) :
    t.put v w' (S.send (scriptPow D v.1 s) w w' x) = (t.vert v).roll s (t.put v w x) :=
  ch.roll v hs hw x

include ch in
theorem ch_put_prefix (v : AllVPlace D.K) {w w' : ℝ} (hw : w ≤ w') (x : (S.V w).obj) :
    t.put v w' (S.send 1 w w' x) = t.put v w x := by
  simpa [script_pow_zero, (op_good_one (Fits.large D.S (n := D.n))).2, Tower.roll_zero] using
    ch_put_pow t ch v le_rfl (by simpa using hw) x

theorem t_exists_win (v : AllVPlace D.K) (d : ℝ) :
    ∃ f : Hom (S.V d).obj ((tBase t v).window ((tBase t v).down d)),
      Surjective f ∧ f.ker = (sqSpot S v.2 d).ker ∧
      ∀ w x, f (sqLow S v.1 d w x) = (tBase t v).cls ((tBase t v).down d) (tInlay t ch v w x) := by
  have hd_eq : (tBase t v).down d = (t.vert v).tail d := by
    change ((t.vert v).tail 0).down d = (t.vert v).tail d
    rw [Lat.tail_down, zero_add]
  rw [hd_eq]
  let e := (t.vert v).tailIso 0 d
  let f := ch.proj v d
  refine ⟨e.symm.hom.comp f, e.symm.surjective.comp (ch.surj v d), ?_, fun w x => ?_⟩
  · rw [← show f.ker = _ from ch.ker v d]
    apply Cut.ext; intro x
    rw [Hom.mem_ker, Hom.mem_ker, Stage.Obj.Hom.comp_apply]
    exact map_eq_zero_iff _ e.symm.injective
  change e.symm (f _) = ((t.vert v).tail 0).cls _ _
  apply e.injective
  rw [Stage.Obj.Iso.apply_symm_apply]
  unfold e
  rw [tailIso_cls]
  exact (ch.see v d w x).symm

def tWin (v : AllVPlace D.K) (d : ℝ) := (t_exists_win t ch v d).choose

theorem tWin_surjective (v : AllVPlace D.K) (d : ℝ) : Surjective (tWin t ch v d) :=
  (t_exists_win t ch v d).choose_spec.1

theorem tWin_ker (v : AllVPlace D.K) (d : ℝ) : (tWin t ch v d).ker = (sqSpot S v.2 d).ker :=
  (t_exists_win t ch v d).choose_spec.2.1

theorem t_len_win_map (v : AllVPlace D.K) (d : ℝ) (Y : (S.V d).obj.Cut) :
    len ((tWin t ch v d).map Y) = len ((sqSpot S v.2 d).map Y) := by
  rw [Hom.len_map, Hom.len_map, tWin_ker]

theorem tWin_low (v : AllVPlace D.K) (d w : ℝ) (x : (S.V w).obj) :
    tWin t ch v d (sqLow S v.1 d w x) = (tBase t v).cls ((tBase t v).down d) (tInlay t ch v w x) :=
  (t_exists_win t ch v d).choose_spec.2.2 w x

theorem tWin_eq (v : AllVPlace D.K) (d : ℝ) (x : (S.V d).obj) :
    tWin t ch v d x = (tBase t v).cls ((tBase t v).down d) (tInlay t ch v d x) := by
  simpa [sqLow_self, Stage.Obj.Hom.one_apply] using tWin_low t ch v d d x

theorem t_trim_win (v : AllVPlace D.K) {a b : ℝ} (h : a ≤ b) :
    (Lat.trim le_rfl ((tBase t v).down_anti h)).comp (tWin t ch v b) =
      (tWin t ch v a).comp (sqLow S v.1 a b) := by
  apply Stage.Obj.Hom.ext; intro x
  rw [Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply, tWin_low, tWin_eq, Lat.trim_cls]

theorem t_exists_probe (v : AllVPlace D.K) (L : (t.vert v).Lat) (w : ℝ) :
    ∃ f : Hom (S.V w).obj ((tBase t v).window L),
      ∀ x, f x = (tBase t v).cls L (tInlay t ch v w x) := by
  obtain ⟨d, hd⟩ := ((tBase t v).ev_down_le L).exists
  refine ⟨(Lat.trim le_rfl hd).comp ((tWin t ch v d).comp (sqLow S v.1 d w)), fun x => ?_⟩
  rw [Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply, tWin_low, Lat.trim_cls]

def tProbe (v : AllVPlace D.K) (L : (t.vert v).Lat) (w : ℝ) := (t_exists_probe t ch v L w).choose

theorem tProbe_eq (v : AllVPlace D.K) (L : (t.vert v).Lat) (w : ℝ) (x : (S.V w).obj) :
    tProbe t ch v L w x = (tBase t v).cls L (tInlay t ch v w x) :=
  (t_exists_probe t ch v L w).choose_spec x

theorem tProbe_base (v : AllVPlace D.K) (d w : ℝ) :
    tProbe t ch v ((tBase t v).down d) w = (tWin t ch v d).comp (sqLow S v.1 d w) := by
  apply Stage.Obj.Hom.ext; intro x
  rw [Stage.Obj.Hom.comp_apply, tWin_low, tProbe_eq]

theorem t_mem_probe_ker (v : AllVPlace D.K) (L : (t.vert v).Lat) (w : ℝ) (x : (S.V w).obj) :
    x ∈ (tProbe t ch v L w).ker ↔ t.put v w x ∈ L := by
  rw [Hom.mem_ker, tProbe_eq, Lat.cls_eq_zero]
  rfl

theorem t_trim_probe (v : AllVPlace D.K) {L K : (t.vert v).Lat} (h : L ≤ K) (w : ℝ) :
    (Lat.trim le_rfl h).comp (tProbe t ch v L w) = tProbe t ch v K w := by
  apply Stage.Obj.Hom.ext; intro x
  rw [Stage.Obj.Hom.comp_apply, tProbe_eq, tProbe_eq, Lat.trim_cls]

theorem t_op_win (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) (d : ℝ) :
    ((ch.op v f).win (ch_op_sends t ch v hf) ((ch_op_sends t ch v hf).down d)).comp (tWin t ch v d) =
      (tWin t ch v d).comp (sqLowAct S v.1 d f) := by
  apply Stage.Obj.Hom.ext; intro x
  rw [Stage.Obj.Hom.comp_apply, tWin_eq, Tower.Hom.win_cls, Stage.Obj.Hom.comp_apply,
    sqLowAct_eq S v.1 d hf le_rfl, Stage.Obj.Hom.comp_apply, tWin_low]
  congr 1
  exact Subtype.ext (ch_put_send t ch v hf le_rfl x).symm

theorem tProbe_prefix (v : AllVPlace D.K) (L : (t.vert v).Lat) {w w' : ℝ} (hw : w ≤ w') :
    (tProbe t ch v L w').comp (S.send 1 w w') = tProbe t ch v L w := by
  apply Stage.Obj.Hom.ext; intro x
  rw [Stage.Obj.Hom.comp_apply, tProbe_eq, tProbe_eq]
  congr 1
  exact Subtype.ext (ch_put_prefix t ch v hw x)

/-! ### `DigitsOk` uniqueness: `t.digit = sqLow S` -/

theorem t_digit_eq_sqLow (hdig : DigitsOk t) : t.digit = sqLow S := by
  funext q d w
  rcases le_total d 0 with hd | hd
  · exact Stage.Obj.Hom.ext fun _ => (cab_subsingleton_V S.toCabinet hd).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [hdig.digit_prefix q d hv, ← hdig.digit_prefix q d hu, hdig.digit_self q d,
      sqLow_left S q hu hv]
    rfl
  · rw [sqLow_right S q hu]
    apply Stage.Obj.Hom.ext; intro x
    rw [Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.zero_apply, ← Hom.mem_ker, hdig.digit_ker q hd w]
    have h1 : S.send (scriptPow D q d) u w =
        (S.send (scriptPow D q d) (w - d) w).comp (S.send 1 u (w - d)) := by
      have hu' : u ≤ w - d := by linarith
      exact (cab_send_comp_one S.toCabinet (f := scriptPow D q d) (op_good_qpow q hd).1
        (script_wc_pow q hd (by linarith)) hu').symm
    rw [h1, Stage.Obj.Hom.comp_apply]
    exact Hom.mem_range.mpr ⟨_, rfl⟩

theorem t_digAct_eq_sqLowAct (hdig : DigitsOk t) (q : Nat.Primes) (d : ℝ)
    {f : D.R} (hf : Op.Good D.n f) :
    t.digAct q d f = sqLowAct S q d f := by
  have hlow := t_digit_eq_sqLow t hdig
  have h1 := hdig.digit_act q d hf (w := d) (w' := d + Op.cost D.n f) le_rfl
  rw [hlow] at h1
  have h2 := sqLow_send S q d hf (v := d) (w := d + Op.cost D.n f) le_rfl
  rw [sqLow_self] at h1 h2
  apply Stage.Obj.Hom.ext; intro x
  have e := DFunLike.congr_fun (h1.symm.trans h2) x
  simpa [Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.one_apply] using e

/-! ### `DigitsOk` fields access for `t` -/

theorem sq_len_spot_range {p : Nat.Primes} (v : VPlace D.K p) {d : ℝ} (hd : 0 ≤ d) :
    len (sqSpot S v d).range = VPlaceWeight v * d := by
  have h : sqSample S p d ⊤ = ⊤ := top_unique (sq_le_sample S p d ⊤)
  rw [← Hom.map_top, ← h, sq_len_spot_sample v hd (sq_module_top S) (r := 1), mul_one]
  · intro a b hab
    change (S.V b).obj.vol ≤ (S.V a).obj.vol + _
    rw [S.V_vol, S.V_vol]
    cases max_choice b 0 <;> linarith [le_max_left a 0, le_max_right a 0]
  · rw [h, mul_one]
    exact sq_V_vol_eq S hd

theorem t_stable_spot_read (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S)
    {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) {X : t.Cut} (h : t.Adm X) :
    (sqSpot S v d).Stable (t.read p d X) := by
  have hrec : ∀ q a Y, t.read q a Y = t_readFn t q a Y := fun _ _ _ => by
    simp only [Tape.read, t_readFn, sqSample, hlow]
  rw [hrec]
  exact t_lowAct_read t hr hsat p d (script_spotGood v d) h h
    (hsat.stable_scalar (op_good_rat (script_spotGood v d)) (script_spotScalar v d) h)

theorem t_low_read (hr : RegisterOk t) (hsat : SaturationOk t)
    (q : Nat.Primes) {a d : ℝ} (ha : a ≤ d) {X : t.Cut} (h : t.Adm X) :
    (sqLow S q a d).map (t_readFn t q d X) = t_readFn t q a X := by
  obtain ⟨x, _, _, l⟩ := t_read_seq t hr hsat h
  have l1 := ((sqLow S q a d).continuous_map.tendsto _).comp (l q d)
  exact tendsto_nhds_unique_of_eventuallyEq l1 (l q a)
    (.of_forall fun n => sq_low_sample S q ha (t.sat (x n)))

theorem t_suffix_read (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) {q : Nat.Primes} {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
    {X : t.Cut} (h : t.Adm X) :
    (S.send (scriptPow D q s) d (d + s)).map (t.read q d X) ≤ t.read q (d + s) X := by
  have hrec : ∀ q' a Y, t.read q' a Y = t_readFn t q' a Y := fun _ _ _ => by
    simp only [Tape.read, t_readFn, sqSample, hlow]
  simp only [hrec]
  rw [← t_low_read t hr hsat q (a := d) (d := d + s) (by linarith) h, ← Hom.comp_map,
    ← sqLowAct_pow S q hd hs rfl]
  exact t_lowAct_read t hr hsat q _ (op_good_qpow q hs).1 h h
    (hsat.stable_scalar (op_good_rat (op_good_qpow q hs).1) (script_scalar_pow D q s) h)

theorem t_displays_iff (v : AllVPlace D.K) (X : t.Cut) (U : (t.vert v).Sub) :
    (∀ d : ℝ, 0 ≤ d → ∀ x : t.vert v,
      (∃ y ∈ tBase t v, y ∈ U ∧ x - y ∈ (tBase t v).down d) ↔
      ∃ z ∈ t.read v.1 d X, x - t.put v d z ∈ (tBase t v).down d) ↔
    ∀ d : ℝ, 0 ≤ d →
      U.cut (tBase t v) ((tBase t v).down d) = (tWin t ch v d).map (t.read v.1 d X) := by
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  constructor
  · intro h
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, e⟩ := (h x).mp ⟨_, x.property, hx, by rw [sub_self]; exact Lat.zero_mem _⟩
      exact Hom.mem_map.mpr ⟨z, hz, by rw [tWin_eq]; exact ((Lat.cls_eq_cls ..).mpr e).symm⟩
    · intro _ hx
      obtain ⟨z, hz, rfl⟩ := Hom.mem_map.mp hx
      obtain ⟨y, hy, k, e⟩ := (h (t.put v d z)).mpr ⟨z, hz, by rw [sub_self]; exact Lat.zero_mem _⟩
      exact Sub.mem_cut.mpr ⟨⟨y, hy⟩, k, by rw [tWin_eq]; exact ((Lat.cls_eq_cls ..).mpr e).symm⟩
  · intro h x
    constructor
    · rintro ⟨y, hy, ky, e⟩
      obtain ⟨z, hz, l⟩ := Hom.mem_map.mp (h.le (Sub.mem_cut.mpr ⟨⟨y, hy⟩, ky, rfl⟩))
      refine ⟨z, hz, ?_⟩
      rw [tWin_eq] at l
      rw [← sub_add_sub_cancel x y]
      exact Lat.add_mem _ e ((Lat.cls_eq_cls ..).mp l.symm)
    · rintro ⟨z, hz, e⟩
      obtain ⟨y, hy, l⟩ := Sub.mem_cut.mp (h.ge ((tWin t ch v d).map_mem hz))
      refine ⟨_, y.property, hy, ?_⟩
      rw [tWin_eq] at l
      rw [← sub_add_sub_cancel x (t.put v d z)]
      exact Lat.add_mem _ e ((Lat.cls_eq_cls ..).mp l.symm)

theorem t_cut_red (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {X : t.Cut} (h : t.Adm X)
    {d : ℝ} (hd : 0 ≤ d) :
    (t.red v X).cut (tBase t v) ((tBase t v).down d) = (tWin t ch v d).map (t.read v.1 d X) := by
  have hrec : ∀ q' a Y, t.read q' a Y = t_readFn t q' a Y := fun _ _ _ => by
    simp only [Tape.read, t_readFn, sqSample, hlow]
  let P : MyBaseProfile (H := S.W.C) (u := VPlaceWeight v.2) (hu := VPlaceWeight_pos v.2)
      (T0 := t.vert v) (tBase t v) :=
    { C := fun d' => (tWin t ch v d').map (t.read v.1 d' X)
      slope := VPlaceWeight v.2 * len X
      len_C := fun {d'} hd' =>
        (t_len_win_map t ch v d' (t.read v.1 d' X)).trans (by
          rw [hrec, t_len_spot_read t hr hsat v.2 hd' h]; ring)
      right := fun {a b} le => by
        calc (Lat.trim le_rfl ((tBase t v).down_anti le)).map ((tWin t ch v b).map (t.read v.1 b X))
            = ((Lat.trim le_rfl ((tBase t v).down_anti le)).comp (tWin t ch v b)).map
                (t.read v.1 b X) := (Hom.comp_map ..).symm
          _ = ((tWin t ch v a).comp (sqLow S v.1 a b)).map (t.read v.1 b X) := by
                rw [t_trim_win t ch v le]
          _ = (tWin t ch v a).map ((sqLow S v.1 a b).map (t.read v.1 b X)) := Hom.comp_map ..
          _ = (tWin t ch v a).map (t.read v.1 a X) := by
                rw [hrec, hrec, t_low_read t hr hsat v.1 le h]
      suffix_mem := fun {d' s} hd' hs x hx => by
        obtain ⟨y, hy, e⟩ := Hom.mem_map.mp hx
        refine Hom.mem_map.mpr ⟨_, t_suffix_read t hr hsat hlow hd' hs h (Hom.map_mem _ hy), ?_⟩
        rw [tWin_eq] at e ⊢
        have e' : (tInlay t ch v d' y).val - x.val ∈ (tBase t v).down d' := (Lat.cls_eq_cls ..).mp e
        have h1 : (t.vert v).roll s ((tInlay t ch v d' y).val - x.val) ∈
            ((tBase t v).down d').down s :=
          Lat.roll_mem_down.mpr e'
        rw [Lat.down_down, map_sub] at h1
        exact (Lat.cls_eq_cls ..).mpr (by
          rw [show (tInlay t ch v (d' + s) ((S.send (scriptPow D v.1 s) d' (d' + s)) y)).val =
            (t.vert v).roll s ((t.put v d') y) from ch_put_pow t ch v hs le_rfl y]
          convert h1 <;> rfl) }
  obtain ⟨U, k⟩ := myBaseProfile_exists_sub P
  have ex : ∃ U : (t.vert v).Sub, ∀ d : ℝ, 0 ≤ d → ∀ x : t.vert v,
      (∃ y ∈ tBase t v, y ∈ U ∧ x - y ∈ (tBase t v).down d) ↔
      ∃ z ∈ t.read v.1 d X, x - t.put v d z ∈ (tBase t v).down d :=
    ⟨U, (t_displays_iff t ch v X U).mpr fun d _ => k d⟩
  rw [Tape.red, ite_eq_left h]
  exact (t_displays_iff t ch v X _).mp (Classical.epsilon_spec ex) d hd

theorem t_mem_red (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {X : t.Cut} (h : t.Adm X)
    (x : (tBase t v).sg) :
    x.val ∈ t.red v X ↔ ∀ d : ℝ, 0 ≤ d →
      (tBase t v).cls ((tBase t v).down d) x ∈ (tWin t ch v d).map (t.read v.1 d X) := by
  constructor
  · intro hx d hd
    rw [← t_cut_red t ch hr hsat hlow v h hd]
    exact Sub.mem_cut.mpr ⟨x, hx, rfl⟩
  · intro hx
    refine Rigid.mem_of_cuts (U := (t.red v X).rigid) x (tBase t v) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    exact (t_cut_red t ch hr hsat hlow v h hd).ge (hx d hd)

include ch in
theorem t_put_sat (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {X : t.Cut} (h : t.Small X)
    {w : ℝ} {x : (S.V w).obj} (hx : x ∈ t.sat X w) :
    t.put v w x ∈ t.red v X := by
  have hrec : ∀ q' a Y, t.read q' a Y = t_readFn t q' a Y := fun _ _ _ => by
    simp only [Tape.read, t_readFn, sqSample, hlow]
  refine (t_mem_red t ch hr hsat hlow v (subset_closure h) (tInlay t ch v w x)).mpr fun d hd => ?_
  rw [← tWin_low, hrec]
  exact Hom.map_mem _ (t_low_sat_le_read t hr hsat v.1 d h w (Hom.map_mem _ hx))

include ch in
theorem t_red_mono' (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {X Y : t.Cut}
    (h : t.Adm X) (k : t.Adm Y) (l : X ≤ Y) :
    t.red v X ≤ t.red v Y := by
  have hrec : ∀ q' a Z, t.read q' a Z = t_readFn t q' a Z := fun _ _ _ => by
    simp only [Tape.read, t_readFn, sqSample, hlow]
  intro x hx
  obtain ⟨d, hd⟩ := ((tBase t v).ev_mem_down x).exists
  obtain ⟨y, hy, rfl⟩ := Lat.mem_down.mp hd
  rw [Sub.roll_mem] at hx ⊢
  refine (t_mem_red t ch hr hsat hlow v k ⟨y, hy⟩).mpr fun s hs => ?_
  have hr_le : t.read v.1 s X ≤ t.read v.1 s Y := by
    rw [hrec, hrec]; exact t_read_mono' t hr hsat v.1 s h k l
  exact Hom.map_mono _ hr_le ((t_mem_red t ch hr hsat hlow v h _).mp hx s hs)

theorem t_op_carries (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f)
    {X Y : t.Cut} (l : t.Adm X → t.Adm Y ∧ (t.act f).map X ≤ Y) :
    (ch.op v f).Carries (t.red v X) (t.red v Y) := by
  have hrec : ∀ q' a Z, t.read q' a Z = t_readFn t q' a Z := fun _ _ _ => by
    simp only [Tape.read, t_readFn, sqSample, hlow]
  by_cases h : t.Adm X
  · intro x hx
    obtain ⟨k, lxy⟩ := l h
    obtain ⟨a, ha⟩ := ((tBase t v).ev_mem_down x).exists
    obtain ⟨y, hy, rfl⟩ := Lat.mem_down.mp ha
    rw [Tower.Hom.map_roll, Sub.roll_mem]
    rw [Sub.roll_mem] at hx
    refine (t_mem_red t ch hr hsat hlow v k ⟨_, ch_op_sends t ch v hf hy⟩).mpr fun d hd => ?_
    have m := (t_mem_red t ch hr hsat hlow v h ⟨y, hy⟩).mp hx d hd
    have m' := ((ch.op v f).win (ch_op_sends t ch v hf) ((ch_op_sends t ch v hf).down d)).map_mem m
    rw [Tower.Hom.win_cls, ← Hom.comp_map, t_op_win t ch v hf, Hom.comp_map] at m'
    have hact : (sqLowAct S v.1 d f).map (t.read v.1 d X) ≤ t.read v.1 d Y := by
      rw [hrec, hrec]; exact t_lowAct_read t hr hsat v.1 d hf h k lxy
    exact Hom.map_mono _ hact m'
  · rw [show t.red v X = ⊥ by rw [Tape.red, ite_eq_right h]]
    intro x hx
    rw [Sub.mem_bot] at hx
    rw [hx, map_zero]
    exact Sub.zero_mem _

include ch in
theorem t_verticalOk (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) : VerticalOk t where
  vert_rank v := by
    have h := t_len_win_map t ch v 1 ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr (tWin_surjective t ch v 1), Hom.map_top,
      sq_len_spot_range v.2 zero_le_one] at h
    rw [show len (⊤ : ((tBase t v).window ((tBase t v).down 1)).Cut) =
      ((tBase t v).window ((tBase t v).down 1)).vol from rfl,
      Lat.vol_down _ zero_le_one, mul_one] at h
    exact mul_left_cancel₀ (VPlaceWeight_pos v.2).ne' h
  rank_red v X h := by
    have hrec : ∀ q' a Z, t.read q' a Z = t_readFn t q' a Z := fun _ _ _ => by
      simp only [Tape.read, t_readFn, sqSample, hlow]
    have k := (t.red v X).len_cut_down (tBase t v) zero_le_one
    rw [t_cut_red t ch hr hsat hlow v h zero_le_one, t_len_win_map, hrec,
      t_len_spot_read t hr hsat v.2 zero_le_one h, mul_one, mul_one] at k
    exact mul_left_cancel₀ (VPlaceWeight_pos v.2).ne' k.symm
  red_mono v _ _ := t_red_mono' t ch hr hsat hlow v
  red_cheap v X Y hx hy := by
    have hrec : ∀ q' a Z, t.read q' a Z = t_readFn t q' a Z := fun _ _ _ => by
      simp only [Tape.read, t_readFn, sqSample, hlow]
    have h : t.Adm (X ⊔ Y) := subset_closure (s := {Z | t.Small Z}) (t_cheap_sup' t hr hsat hx hy).1
    have hx' : t.Adm X := subset_closure (s := {Z | t.Small Z}) hx.1
    have hy' : t.Adm Y := subset_closure (s := {Z | t.Small Z}) hy.1
    refine sub_sg_eq_sup (tBase t v)
      (t_red_mono' t ch hr hsat hlow v hx' h le_sup_left)
      (t_red_mono' t ch hr hsat hlow v hy' h le_sup_right) ?_
    rw [t_cut_red t ch hr hsat hlow v h zero_le_one,
      t_cut_red t ch hr hsat hlow v hx' zero_le_one,
      t_cut_red t ch hr hsat hlow v hy' zero_le_one,
      hrec, hrec, hrec, t_read_sup_cheap' t hr hsat v.1 1 hx hy, Hom.map_sup]

end WinAndRed

end Conjectures.Bsd.ShaAvTapeP457SolProfHn
