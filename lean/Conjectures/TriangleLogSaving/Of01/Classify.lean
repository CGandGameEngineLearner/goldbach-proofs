import Conjectures.TriangleLogSaving.Of01.CliquePC
import Conjectures.TriangleLogSaving.Oa07.Witnesses

namespace OF01Proof
open OA07Frame Finset

def P20Spec : List (ℕ × List ℕ) :=
  [
    (179, [86, 177]),
    (86, [177]),
    (177, [86]),
    (104, [33, 175]),
    (35, [62, 86]),
    (91, [96, 143]),
    (131, [96, 143]),
    (164, [143, 175]),
    (86, [2, 18, 27]),
    (27, [2, 18, 177]),
    (4, [8, 18, 22]),
    (57, [4, 15, 173]),
    (72, [4, 18, 175]),
    (118, [11, 27, 105]),
    (14, [18, 19, 89]),
    (48, [15, 22, 106]),
    (172, [18, 22, 95]),
    (157, [64, 91, 138]),
    (177, [2, 18, 27]),
    (8, [4, 18, 22])
  ]

def P20 : Finset (ℕ × Finset ℕ) :=
  (P20Spec.map fun p => (p.1, p.2.toFinset)).toFinset

lemma P20_card : P20.card = 20 := by decide +kernel

lemma mem_P20_of_mem_spec {e : ℕ} {L : List ℕ} (h : (e, L) ∈ P20Spec) :
    (e, L.toFinset) ∈ P20 :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, L), h, rfl⟩)

-- Extra 2 witnesses beyond OA07Frame.witTable (16 witnesses)
def extraWits : List (ℕ × ℕ) :=
  [
    (0x1000100010007000100070001000b00210001000100010001000b0001000b0007000b000100010003000100010001001500010001001f000b00010001000b000b00010009000100010017000100010001011701210007000f000f00070021000f000100010001000100010001000b00010001000b000300010001000f0013000f000f0001000100010013000b0001000100010011000f008c008700870005000f008900170003000100010001000100110003000b000b00010007000100090001000100010001000100010001000100010001000100010001000100010001000100010275000d000d000100010001000100010001000100090009000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001, 0xf000b000b0001000f0001000700010001000700070001000f0001000b000100010001000f00070001000f0007000700010003000700010001000f000500010001000b0001000b000b0001000300030007011f0117000100010001000100010001000f000b000b000b000b000f00010007000b00010001000b000f0001000100010001000f00170013000100010011000b00210001000100860095009d00010001008700010001000d00030009000f000100010001000100090001000b0001001100010001000100010001000100010001000100010001000100010001000100190019025d00010001000d00010001000100010001000100010001000900010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001),
    (0x100010051004b0001000100010001011d0007004d000100010029000500010039000f0001002d006f00010001004d008900010001003100010001004100eb00010051000100050001007b006d00010021001f000100130057007f000100fd008b0001000100050001000500010001000303c403c500330005034900010384035e0083000100010001006d000100010001000100010083000100010001006700830079001100bf00010001000100010021007b0001008d0001000100050035000100010001000103c50001000100010001000100010001004100010001000100010001007f000100010001002d002d0e4200010001000103c5000100010001000100010001000100010001000100010001000100010001000100010093009300010001000100010001034a000100010001000100010001000100010001000100010001000100010001000100010001000100010001, 0x1300010001000100bf004d004b0051000100010001003f00830001000100050001000100cd000100010085002700010001000500450001000100d70001000100050001001f000100eb000100010003000100010001000100010001000700010001008f006d0001008d0001008b0001000103c403c90001000103cb000f034a034a000100850015006d000100050021002900ef000d00010061008300110001000100010001000100c500790035007b00010001000500010035006d00010001002100010001000103c500010001000100010001004100410001000100010001007f007f0001000100010001000100010e6e00010001000103c5000100010001000100010001000100010001000100010001000100010001000100010001000100930001000100010001034a000100010001000100010001000100010001000100010001000100010001000100010001000100010001)
  ]

def getWitPair (idx : ℕ) : ℕ × ℕ :=
  if idx < 16 then
    let entry := witTable.getD idx (179, 0, 0)
    (entry.2.1, entry.2.2)
  else
    extraWits.getD (idx - 16) (0, 0)

def P20WitSpec : List (ℕ × List ℕ × ℕ) :=
  [
    (179, [86, 177], 0),
    (86, [177], 0),
    (177, [86], 0),
    (104, [33, 175], 1),
    (35, [62, 86], 2),
    (91, [96, 143], 3),
    (131, [96, 143], 4),
    (164, [143, 175], 5),
    (86, [2, 18, 27], 6),
    (27, [2, 18, 177], 7),
    (4, [8, 18, 22], 8),
    (57, [4, 15, 173], 9),
    (72, [4, 18, 175], 10),
    (118, [11, 27, 105], 11),
    (14, [18, 19, 89], 12),
    (48, [15, 22, 106], 13),
    (172, [18, 22, 95], 14),
    (157, [64, 91, 138], 15),
    (177, [2, 18, 27], 16),
    (8, [4, 18, 22], 17)
  ]

def checkP20Entry (item : ℕ × List ℕ × ℕ) : Bool :=
  let e := item.1
  let G := item.2.1
  let (wp, vp) := getWitPair item.2.2
  let totW := (List.range 171).foldl (fun acc x => acc + getU16 wp x) 0
  let totV := (List.range 171).foldl (fun acc x => acc + getU16 vp x) 0
  decide (e < 180) &&
  (List.range 171).all (fun x => decide (0 < getU16 wp x)) &&
  (List.range 171).all (fun x => decide (0 < getU16 vp x)) &&
  ((List.range 171).any fun x => getU16 wp x != getU16 vp x) &&
  G.all (fun i => decide (i < 179 ∧ i ≠ e)) &&
  (List.zip (List.range 179) rowTable).all (fun (i, r) =>
    let sw := totW - 2 * r.foldl (fun acc x => acc + getU16 wp x) 0
    let sv := totV - 2 * r.foldl (fun acc x => acc + getU16 vp x) 0
    if i == e then sw != sv
    else (sw * sw == sv * sv) && ((sw != sv) == G.contains i))

def checkAllP20Wits : Bool := P20WitSpec.all checkP20Entry

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma checkAllP20Wits_ok : checkAllP20Wits = true := by decide +kernel

lemma P20Spec_eq_map : P20Spec = P20WitSpec.map (fun item => (item.1, item.2.1)) := by decide +kernel

-- Upper-bound classification for depTriples
def depTriplesCheck : Bool :=
  depTriples.all fun (i, j, k) =>
    (i == 86 && k == 177) &&
    (List.range 179).all fun r =>
      (r == i || r == j || r == k) ||
      (canKill (f4 r) (f4 i) (f4 j) (f4 k) && canKill (f4 j) (f4 i) (f4 k) (f4 r))

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma depTriplesCheck_ok : depTriplesCheck = true := by decide +kernel

-- Upper-bound classification for all 115 depQuads
def depQuadClassify (i j k r : ℕ) : Bool :=
  let k0 := canKill (f4 i) (f4 j) (f4 k) (f4 r)
  let k1 := canKill (f4 j) (f4 i) (f4 k) (f4 r)
  let k2 := canKill (f4 k) (f4 i) (f4 j) (f4 r)
  let n0 := canForceNZ (f4 i) (f4 j) (f4 k) (f4 r)
  let n1 := canForceNZ (f4 j) (f4 i) (f4 k) (f4 r)
  let n2 := canForceNZ (f4 k) (f4 i) (f4 j) (f4 r)
  (k0 || n0) && (k1 || n1) && (k2 || n2) &&
  let kept := (if n0 then [i] else []) ++ (if n1 then [j] else []) ++ (if n2 then [k] else [])
  P20Spec.any fun p => p.1 == r && p.2.all (fun x => kept.contains x) && kept.all (fun x => p.2.contains x)

def checkAllDepQuads : Bool :=
  depQuads.all fun (i, j, k, r, _) => depQuadClassify i j k r

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma checkAllDepQuads_ok : checkAllDepQuads = true := by decide +kernel

lemma list_toFinset_eq_of_contains {A B : List ℕ}
    (h1 : A.all (fun x => B.contains x) = true)
    (h2 : B.all (fun x => A.contains x) = true) :
    A.toFinset = B.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  constructor
  · intro hx
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 x hx)
  · intro hx
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h2 x hx)

noncomputable section
open scoped Classical

set_option maxRecDepth 8192 in
lemma pure_clique_mem_P20 {e : ℕ} {m d : ℕ → ℝ}
    (he180 : e < 180)
    (h : Scene e m d)
    (hnd : ¬ ∀ x ∈ D, d x = 0)
    (hediff : e = 179 ∨ score d e ≠ 0)
    (pairs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j)
    (noPC : ¬ ∃ a ∈ active e d, 28 ≤ a ∧ label a ∈ active e d) :
    (e, active e d) ∈ P20 := by
  have hrep_eq : reps (active e d) = active e d := by
    refine Subset.antisymm (filter_subset ..) fun a ha => ?_
    refine mem_filter.mpr ⟨ha, fun b hb hlab => ?_⟩
    by_contra hlt
    have hab : a < b := lt_of_not_ge hlt
    have haI : a < 179 := mem_range.mp (act_in e d ha)
    have hbI : b < 179 := mem_range.mp (act_in e d hb)
    have htouch := touched (act_in e d ha) (act_in e d hb) (pairs a ha b hb)
    have ha28 : a < 28 := by
      by_contra hge
      have h28b : 28 ≤ b := by omega
      have heq := brothers ⟨a, haI⟩ ⟨b, hbI⟩ (show 28 ≤ a by omega) h28b hlab.symm htouch
      have : a = b := congrArg Fin.val heq
      omega
    have hb28 : 28 ≤ b := by
      by_contra hlt2
      have h1 := low ha28
      have h2 := low (show b < 28 by omega)
      omega
    have halab : label b = a := by rw [hlab, low ha28]
    exact noPC ⟨b, hb, hb28, halab ▸ ha⟩
  have hfam0 : Family (active e d) := hrep_eq ▸ rep_fam (act_in e d) pairs
  obtain ⟨W, hAW, hWfam, hW3⟩ := hfam0.fill
  obtain ⟨i, hiW, j, hjW, k, hkW, ij, jk, hWeq⟩ := hWfam.triangle hW3
  have hiI : i ∈ I := hWfam.rows hiW
  have hjI : j ∈ I := hWfam.rows hjW
  have hkI : k ∈ I := hWfam.rows hkW
  have hij : i ≠ j := fun he => (he ▸ ij).false
  have hik : i ≠ k := fun he => (he ▸ (ij.trans jk)).false
  have hjk : j ≠ k := fun he => (he ▸ jk).false
  have hEq_of_r : ∀ r ∈ I, r ≠ i → r ≠ j → r ≠ k →
      (∀ a ∈ I, a ≠ i → a ≠ j → a ≠ k → a ≠ r → score d a = 0) →
      equation (f4 i) (f4 j) (f4 k) (f4 r) (score d i) (score d j) (score d k) (score d r) := by
    intro r hr hri hrj hrk hoff l
    have hsub : ({i, j, k, r} : Finset ℕ) ⊆ I := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> assumption
    have hsum : ∑ a ∈ ({i, j, k, r} : Finset ℕ), (f4 a l : ℝ) * score d a = 0 := by
      rw [sum_subset hsub (fun a ha hna => by
        simp only [mem_insert, mem_singleton, not_or] at hna
        rw [hoff a ha hna.1 hna.2.1 hna.2.2.1 hna.2.2.2, mul_zero])]
      exact annihilate4 d l
    rw [sum_insert (by simp [hij, hik, hri.symm]),
        sum_insert (by simp [hjk, hrj.symm]),
        sum_insert (by simp [hrk.symm]),
        sum_singleton] at hsum
    linarith only [hsum]
  have kill_from_vol : ∀ r ∈ I, r ≠ i → r ≠ j → r ≠ k →
      (∀ a ∈ I, a ≠ i → a ≠ j → a ≠ k → a ≠ r → score d a = 0) →
      vol (f4 i) (f4 j) (f4 k) (f4 r) ≠ 0 → False := by
    intro r hr hri hrj hrk hoff hvol
    obtain ⟨s1, s2, s3, s4⟩ := independent hvol (hEq_of_r r hr hri hrj hrk hoff)
    apply hnd
    apply from_zero
    intro a ha
    by_cases h1 : a = i; · exact h1 ▸ s1
    by_cases h2 : a = j; · exact h2 ▸ s2
    by_cases h3 : a = k; · exact h3 ▸ s3
    by_cases h4 : a = r; · exact h4 ▸ s4
    exact hoff a ha h1 h2 h3 h4
  have handle_triple : (i, j, k) ∈ depTriples → ∀ r ∈ I, r ≠ i → r ≠ j → r ≠ k →
      (∀ a ∈ I, a ≠ i → a ≠ j → a ≠ k → a ≠ r → score d a = 0) →
      score d j = 0 ∧ score d r = 0 ∧ i = 86 ∧ k = 177 := by
    intro htri r hr hri hrj hrk hoff
    have hchk := List.all_eq_true.mp depTriplesCheck_ok (i, j, k) htri
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨hi86, hk177⟩, hrall⟩ := hchk
    have hr1 := List.all_eq_true.mp hrall r (List.mem_range.mpr (mem_range.mp hr))
    rw [beq_false_of_ne hri, beq_false_of_ne hrj, beq_false_of_ne hrk] at hr1
    simp only [Bool.or_false, Bool.false_or, Bool.and_eq_true] at hr1
    have hEq := hEq_of_r r hr hri hrj hrk hoff
    obtain ⟨u1, ha1, hb1, hc1, hd1⟩ := canKill_ok hr1.1
    obtain ⟨u2, ha2, hb2, hc2, hd2⟩ := canKill_ok hr1.2
    exact ⟨kill1_of_u hEq ha2 hb2 hc2 hd2, kill3_of_u hEq ha1 hb1 hc1 hd1, hi86, hk177⟩
  by_cases he_out : e < 179 ∧ e ≠ i ∧ e ≠ j ∧ e ≠ k
  · obtain ⟨he179, hei, hej, hek⟩ := he_out
    have heI : e ∈ I := mem_range.mpr he179
    have he_nz : score d e ≠ 0 := hediff.resolve_left (by omega)
    have hoff : ∀ a ∈ I, a ≠ i → a ≠ j → a ≠ k → a ≠ e → score d a = 0 := by
      intro a ha hai haj hak hae
      by_contra hnz
      have haW : a ∈ W := hAW (mem_filter.mpr ⟨mem_erase.mpr ⟨hae, ha⟩, hnz⟩)
      rw [hWeq] at haW; simp [hai, haj, hak] at haW
    rcases classify_quad hiI hjI hkI heI ij jk
        (hWfam.hits _ hiW _ hjW) (hWfam.hits _ hiW _ hkW) (hWfam.hits _ hjW _ hkW)
        hei hej hek with hvol | htri | ⟨t, hquad⟩
    · exact (kill_from_vol e heI hei hej hek hoff hvol).elim
    · obtain ⟨_, hre0, _, _⟩ := handle_triple htri e heI hei hej hek hoff
      exact (he_nz hre0).elim
    · have hchk := List.all_eq_true.mp checkAllDepQuads_ok _ hquad
      dsimp only [depQuadClassify] at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨hs0, hs1⟩, hs2⟩, hspec⟩ := hchk
      have hEq := hEq_of_r e heI hei hej hek hoff
      have hi_iff : (score d i ≠ 0) ↔ canForceNZ (f4 i) (f4 j) (f4 k) (f4 e) = true := by
        constructor
        · intro hnz
          rcases Bool.or_eq_true_iff.mp hs0 with hk0 | hn0
          · obtain ⟨u, hu1, hu2, hu3, hub⟩ := canKill_ok hk0
            exact absurd (kill0_of_u hEq hu1 hu2 hu3 hub) hnz
          · exact hn0
        · intro hn0
          obtain ⟨u, hu1, hu2, hub, hud⟩ := canForceNZ_ok hn0
          exact nz0_of_u hEq hu1 hu2 hub hud he_nz
      have hj_iff : (score d j ≠ 0) ↔ canForceNZ (f4 j) (f4 i) (f4 k) (f4 e) = true := by
        constructor
        · intro hnz
          rcases Bool.or_eq_true_iff.mp hs1 with hk1 | hn1
          · obtain ⟨u, hu1, hu2, hu3, hub⟩ := canKill_ok hk1
            exact absurd (kill1_of_u hEq hu1 hu2 hu3 hub) hnz
          · exact hn1
        · intro hn1
          obtain ⟨u, hu1, hu2, hub, hud⟩ := canForceNZ_ok hn1
          exact nz1_of_u hEq hu1 hu2 hub hud he_nz
      have hk_iff : (score d k ≠ 0) ↔ canForceNZ (f4 k) (f4 i) (f4 j) (f4 e) = true := by
        constructor
        · intro hnz
          rcases Bool.or_eq_true_iff.mp hs2 with hk2 | hn2
          · obtain ⟨u, hu1, hu2, hu3, hub⟩ := canKill_ok hk2
            exact absurd (kill2_of_u hEq hu1 hu2 hu3 hub) hnz
          · exact hn2
        · intro hn2
          obtain ⟨u, hu1, hu2, hub, hud⟩ := canForceNZ_ok hn2
          exact nz2_of_u hEq hu1 hu2 hub hud he_nz
      let kept := (if canForceNZ (f4 i) (f4 j) (f4 k) (f4 e) then [i] else []) ++
                  (if canForceNZ (f4 j) (f4 i) (f4 k) (f4 e) then [j] else []) ++
                  (if canForceNZ (f4 k) (f4 i) (f4 j) (f4 e) then [k] else [])
      have hact_eq : active e d = kept.toFinset := by
        ext a
        simp only [kept, List.toFinset_append, mem_union]
        constructor
        · intro ha
          have haW : a ∈ W := hAW ha
          have hnz : score d a ≠ 0 := (mem_filter.mp ha).2
          rw [hWeq] at haW
          simp only [mem_insert, mem_singleton] at haW
          rcases haW with rfl | rfl | rfl
          · left; left; simp [hi_iff.mp hnz]
          · left; right; simp [hj_iff.mp hnz]
          · right; simp [hk_iff.mp hnz]
        · intro ha
          rcases ha with (ha1 | ha2) | ha3
          · split_ifs at ha1 with hn0
            · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_singleton] at ha1
              subst ha1
              exact mem_filter.mpr ⟨mem_erase.mpr ⟨hei.symm, hiI⟩, hi_iff.mpr hn0⟩
            · simp at ha1
          · split_ifs at ha2 with hn1
            · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_singleton] at ha2
              subst ha2
              exact mem_filter.mpr ⟨mem_erase.mpr ⟨hej.symm, hjI⟩, hj_iff.mpr hn1⟩
            · simp at ha2
          · split_ifs at ha3 with hn2
            · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_singleton] at ha3
              subst ha3
              exact mem_filter.mpr ⟨mem_erase.mpr ⟨hek.symm, hkI⟩, hk_iff.mpr hn2⟩
            · simp at ha3
      obtain ⟨p, hpSpec, hpMatch⟩ := List.any_eq_true.mp hspec
      simp only [Bool.and_eq_true, beq_iff_eq] at hpMatch
      have heq_set : p.2.toFinset = kept.toFinset :=
        list_toFinset_eq_of_contains hpMatch.1.2 hpMatch.2
      rw [hact_eq, ← heq_set, ← hpMatch.1.1]
      exact mem_P20_of_mem_spec hpSpec
  · -- e = 179 or e in {i, j, k}
    obtain ⟨r, hrI, hri, hrj, hrk, hr_not_quad⟩ := exists_non_depQuad i j k
    have he_in : e = 179 ∨ e = i ∨ e = j ∨ e = k := by
      by_cases h179 : e = 179
      · exact Or.inl h179
      · push Not at he_out
        have hlt : e < 179 := by omega
        have := he_out hlt
        tauto
    have hoff : ∀ a ∈ I, a ≠ i → a ≠ j → a ≠ k → a ≠ r → score d a = 0 := by
      intro a ha hai haj hak _
      by_contra hnz
      have hae : a ≠ e := by
        rcases he_in with rfl | rfl | rfl | rfl
        · exact (mem_range.mp ha).ne
        · exact hai
        · exact haj
        · exact hak
      have haW : a ∈ W := hAW (mem_filter.mpr ⟨mem_erase.mpr ⟨hae, ha⟩, hnz⟩)
      rw [hWeq] at haW; simp [hai, haj, hak] at haW
    rcases classify_quad hiI hjI hkI hrI ij jk
        (hWfam.hits _ hiW _ hjW) (hWfam.hits _ hiW _ hkW) (hWfam.hits _ hjW _ hkW)
        hri hrj hrk with hvol | htri | ⟨t, hquad⟩
    · exact (kill_from_vol r hrI hri hrj hrk hoff hvol).elim
    · obtain ⟨hj0, hr0, rfl, rfl⟩ := handle_triple htri r hrI hri hrj hrk hoff
      have hsupp : ∀ a ∈ I, a ≠ 86 → a ≠ 177 → score d a = 0 := by
        intro a ha h86 h177
        by_cases haj : a = j; · exact haj ▸ hj0
        by_cases har : a = r; · exact har ▸ hr0
        exact hoff a ha h86 haj h177 har
      have h86_nz : score d 86 ≠ 0 := by
        intro h0
        apply hnd
        exact rankOK d (mem_range.mpr (by decide : 177 < 179)) fun a ha => by
          obtain ⟨hne, haI⟩ := mem_erase.mp ha
          by_cases h86 : a = 86; · exact h86 ▸ h0
          exact hsupp a haI h86 hne
      have h177_nz : score d 177 ≠ 0 := by
        intro h0
        apply hnd
        exact rankOK d (mem_range.mpr (by decide : 86 < 179)) fun a ha => by
          obtain ⟨hne, haI⟩ := mem_erase.mp ha
          by_cases h177 : a = 177; · exact h177 ▸ h0
          exact hsupp a haI hne h177
      have he_not_j : e ≠ j := by
        intro hej
        rcases hediff with h179 | hnz
        · have := mem_range.mp hjI; omega
        · exact hnz (hej ▸ hj0)
      rcases he_in with rfl | rfl | rfl | rfl
      · have hact : active 179 d = ([86, 177] : List ℕ).toFinset := by
          ext a
          simp only [active, mem_filter, mem_erase, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, mem_insert, mem_singleton]
          constructor
          · rintro ⟨⟨_, haI⟩, hnz⟩
            by_contra hnot; push Not at hnot
            exact hnz (hsupp a haI hnot.1 hnot.2)
          · rintro (rfl | rfl)
            · exact ⟨⟨by decide, mem_range.mpr (by decide)⟩, h86_nz⟩
            · exact ⟨⟨by decide, mem_range.mpr (by decide)⟩, h177_nz⟩
        rw [hact]
        exact mem_P20_of_mem_spec (by decide)
      · have hact : active 86 d = ([177] : List ℕ).toFinset := by
          ext a
          simp only [active, mem_filter, mem_erase, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, mem_singleton]
          constructor
          · rintro ⟨⟨hne, haI⟩, hnz⟩
            by_contra h177
            exact hnz (hsupp a haI hne h177)
          · rintro rfl
            exact ⟨⟨by decide, mem_range.mpr (by decide)⟩, h177_nz⟩
        rw [hact]
        exact mem_P20_of_mem_spec (by decide)
      · exact (he_not_j rfl).elim
      · have hact : active 177 d = ([86] : List ℕ).toFinset := by
          ext a
          simp only [active, mem_filter, mem_erase, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, mem_singleton]
          constructor
          · rintro ⟨⟨hne, haI⟩, hnz⟩
            by_contra h86
            exact hnz (hsupp a haI h86 hne)
          · rintro rfl
            exact ⟨⟨by decide, mem_range.mpr (by decide)⟩, h86_nz⟩
        rw [hact]
        exact mem_P20_of_mem_spec (by decide)
    · exact (hr_not_quad t hquad).elim

-- Main upper bound: every good pattern is in P20
lemma mem_P20_of_good {e : ℕ} {G : Finset ℕ}
    (he180 : e < 180)
    {w v : ℕ → ℝ}
    (hw : (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card)
    (hv : (∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (D.filter fun x => 0 < v x).card)
    (hne : ¬ ∀ x ∈ D, w x = v x)
    (hsq : ∀ i ∈ I.erase e, score w i ^ 2 = score v i ^ 2)
    (hG : (I.erase e).filter (fun i => score w i ≠ score v i) = G)
    (hediff : e = 179 ∨ score w e ≠ score v e) :
    (e, G) ∈ P20 := by
  have hsc := make_scene hw.1 hv.1 hw.2 hsq
  have hscore_sub : ∀ i, score (w - v) i = score w i - score v i := by
    intro i; simp [score, Pi.sub_apply, sum_sub_distrib]; ring
  have hact_eq : active e (w - v) = G := by
    rw [← hG]; ext i
    simp only [active, mem_filter, hscore_sub, sub_ne_zero]
  have hnd : ¬ ∀ x ∈ D, (w - v) x = 0 := by
    intro h0; exact hne fun x hx => sub_eq_zero.mp (h0 x hx)
  have hediff' : e = 179 ∨ score (w - v) e ≠ 0 := by
    rcases hediff with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by rw [hscore_sub]; exact sub_ne_zero.mpr h2)
  rw [← hact_eq]
  by_cases hpairs : ∀ i ∈ active e (w - v), ∀ j ∈ active e (w - v), touch i j
  · by_cases hpc : ∃ a ∈ active e (w - v), 28 ≤ a ∧ label a ∈ active e (w - v)
    · exact (hnd (pc_clique_zero hsc hpairs hpc)).elim
    · exact pure_clique_mem_P20 he180 hsc hnd hediff' hpairs hpc
  · push Not at hpairs
    obtain ⟨i, hi, j, hj, hno⟩ := hpairs
    have hdisj : Disjoint (R i) (R j) := not_not.mp hno
    have hsub := full hsc (inside i) (inside j) (hsc.bal i hi) (hsc.bal j hj) hdisj
    have hzero := recover_bucket hsc (label_lt i) (label_lt j)
      (hsub.trans (union_subset_union (fun _ hx => par hx) (fun _ hx => par hx)))
    exact (hnd hzero).elim

-- Main lower bound: every entry of P20 has a strictly positive witness!
lemma pos_witness_of_mem_P20 {z : ℕ × Finset ℕ} (hz : z ∈ P20) :
    z.1 < 180 ∧ z.2 ⊆ I ∧
    ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧ (¬ ∀ x ∈ D, w x = v x) ∧
      (∀ i ∈ I.erase z.1, score w i ^ 2 = score v i ^ 2) ∧
      ((I.erase z.1).filter fun i => score w i ≠ score v i) = z.2 ∧
      (z.1 = 179 ∨ score w z.1 ≠ score v z.1) := by
  obtain ⟨⟨e, G⟩, hspec, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  rw [P20Spec_eq_map] at hspec
  obtain ⟨⟨e', G', wi⟩, hwmem, heq⟩ := List.mem_map.mp hspec
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  have hchk := List.all_eq_true.mp checkAllP20Wits_ok (e', G', wi) hwmem
  dsimp only [checkP20Entry] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨he180, hwpos⟩, hvpos⟩, hne⟩, hGin⟩, hrows⟩ := hchk
  let wp := (getWitPair wi).1
  let vp := (getWitPair wi).2
  let w : ℕ → ℝ := fun x => (getU16 wp x : ℝ)
  let v : ℕ → ℝ := fun x => (getU16 vp x : ℝ)
  have hsc_eq (p : ℕ) {i : ℕ} (hi : i < 179) :
      score (fun x => (getU16 p x : ℝ)) i =
      (((List.range 171).foldl (fun acc x => acc + getU16 p x) 0 -
        2 * (rows i).foldl (fun acc x => acc + getU16 p x) 0 : ℤ) : ℝ) := by
    rw [← readout]
    exact wit_lin_eq p hi
  have hGsub : G'.toFinset ⊆ I := by
    intro i hi
    have h1 := of_decide_eq_true (List.all_eq_true.mp hGin i (List.mem_toFinset.mp hi))
    exact mem_range.mpr h1.1
  refine ⟨of_decide_eq_true he180, hGsub, w, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact Int.cast_pos.mpr (of_decide_eq_true (List.all_eq_true.mp hwpos x (List.mem_range.mpr (mem_range.mp hx))))
  · intro x hx
    exact Int.cast_pos.mpr (of_decide_eq_true (List.all_eq_true.mp hvpos x (List.mem_range.mpr (mem_range.mp hx))))
  · intro hall
    obtain ⟨x, hx, hne_x⟩ := List.any_eq_true.mp hne
    have hx' : x < 171 := List.mem_range.mp hx
    exact (bne_iff_ne.mp hne_x) (Int.cast_injective (hall x (mem_range.mpr hx')))
  · intro i hi
    obtain ⟨hie, hiI⟩ := mem_erase.mp hi
    have hi' : i < 179 := mem_range.mp hiI
    have hlenR : rowTable.length = 179 := rowTable_len
    have hzipR : (i, rows i) ∈ List.zip (List.range 179) rowTable := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hlenR, hi'], by simp [rows, hlenR, hi']⟩
    have hr := List.all_eq_true.mp hrows _ hzipR
    dsimp only at hr
    rw [beq_false_of_ne hie, if_neg Bool.false_ne_true] at hr
    have hsq_int : ((List.range 171).foldl (fun acc x => acc + getU16 wp x) 0 -
        2 * (rows i).foldl (fun acc x => acc + getU16 wp x) 0) ^ 2 =
        ((List.range 171).foldl (fun acc x => acc + getU16 vp x) 0 -
        2 * (rows i).foldl (fun acc x => acc + getU16 vp x) 0) ^ 2 := by
      have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr).1
      simpa only [sq] using h1
    rw [hsc_eq wp hi', hsc_eq vp hi']
    exact_mod_cast hsq_int
  · ext i
    simp only [mem_filter, mem_erase, List.mem_toFinset]
    constructor
    · rintro ⟨⟨hie, hiI⟩, hne_i⟩
      have hi' : i < 179 := mem_range.mp hiI
      have hlenR : rowTable.length = 179 := rowTable_len
      have hzipR : (i, rows i) ∈ List.zip (List.range 179) rowTable := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hlenR, hi'], by simp [rows, hlenR, hi']⟩
      have hr := List.all_eq_true.mp hrows _ hzipR
      dsimp only at hr
      rw [beq_false_of_ne hie, if_neg Bool.false_ne_true] at hr
      have hiff := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr).2
      have hne_int : ((List.range 171).foldl (fun acc x => acc + getU16 wp x) 0 -
          2 * (rows i).foldl (fun acc x => acc + getU16 wp x) 0) ≠
          ((List.range 171).foldl (fun acc x => acc + getU16 vp x) 0 -
          2 * (rows i).foldl (fun acc x => acc + getU16 vp x) 0) := by
        intro heq_i
        apply hne_i
        rw [hsc_eq wp hi', hsc_eq vp hi']
        exact_mod_cast heq_i
      have hbt : (((List.range 171).foldl (fun acc x => acc + getU16 wp x) 0 -
          2 * (rows i).foldl (fun acc x => acc + getU16 wp x) 0) !=
          ((List.range 171).foldl (fun acc x => acc + getU16 vp x) 0 -
          2 * (rows i).foldl (fun acc x => acc + getU16 vp x) 0)) = true :=
        bne_iff_ne.mpr hne_int
      rw [hbt] at hiff
      exact List.contains_iff_mem.mp hiff.symm
    · intro hiG
      have h1 := of_decide_eq_true (List.all_eq_true.mp hGin i hiG)
      refine ⟨⟨h1.2, mem_range.mpr h1.1⟩, ?_⟩
      have hlenR : rowTable.length = 179 := rowTable_len
      have hzipR : (i, rows i) ∈ List.zip (List.range 179) rowTable := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hlenR, h1.1], by simp [rows, hlenR, h1.1]⟩
      have hr := List.all_eq_true.mp hrows _ hzipR
      dsimp only at hr
      rw [beq_false_of_ne h1.2, if_neg Bool.false_ne_true] at hr
      have hiff := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr).2
      have hct : G'.contains i = true := List.contains_iff_mem.mpr hiG
      rw [hct] at hiff
      have hne_int := bne_iff_ne.mp hiff
      rw [hsc_eq wp h1.1, hsc_eq vp h1.1]
      exact fun heq_r => hne_int (Int.cast_injective heq_r)
  · by_cases h179 : e' = 179
    · exact Or.inl h179
    · right
      have he' : e' < 179 := by have := of_decide_eq_true he180; omega
      have hlenR : rowTable.length = 179 := rowTable_len
      have hzipR : (e', rows e') ∈ List.zip (List.range 179) rowTable := by
        rw [List.mem_iff_getElem]
        exact ⟨e', by simp [hlenR, he'], by simp [rows, hlenR, he']⟩
      have hr := List.all_eq_true.mp hrows _ hzipR
      dsimp only at hr
      simp only [beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hr
      rw [hsc_eq wp he', hsc_eq vp he']
      exact fun heq_r => hr (Int.cast_injective heq_r)

end

end OF01Proof
