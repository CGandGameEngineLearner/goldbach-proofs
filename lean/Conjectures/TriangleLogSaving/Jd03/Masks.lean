import Conjectures.TriangleLogSaving.Jg07

/- SPDX-License-Identifier: Apache-2.0
Use fyyyaug's JG07 permutation and its 166 successful masks. Adding point
81 to each missing row moves it into the realizable space. Each new word
below indexes its selected primes by their value, not by their ordinal. -/

open Finset PhaseRows
open JRSeven (D I q row cut)
namespace JD03

def missing : ℕ := 340010391270261058961408
def B := I.filter fun i => missing.testBit i

lemma size_B : B.card = 9 := by decide +kernel

def extra : List (ℕ × ℕ) :=
  [(28, 5486124070071026481377906378411975249254214536433302643173000246052503557234946603705634655646514335665135710571918649147327510985514010415188354775127565537663667746651548380112166579511694854842653214495288890550679981662548263082204624343544409281999992890226143934226942979277201747660011220716628012),
   (29, 5486124070071026558683040713939130568911673418536856943615260466995441862873048682844251062132919189911001193566976646584371613756089891941245931052489467884519670621653465923187864095510003343867094773436254444215009154667643566774828167796241213558911684355532240122524547964877222857793053501260169256),
   (30, 5486124068793688759409789681037330104910014064814208286363106837117271188544652342343889869384562192446124555986058572606095704896854983478945930349190577375833830437466116651636103538067834490419127383594118382438735377072683250547723065880283633307658504086166184738974322049573292554674202026059636772),
   (31, 5486144997994716392638776845142730688419672314255831412235785496944295350264409712529081001219551519829100508132336144051487763732506182485176224535721147227899653897761203744574102295308441280176502355257152229464704410484988339407793019491970714455290186845708231641037969581586356524359309682258092200),
   (33, 5486124068794936160792866945718391500916867337385778208032201093356728000557943092628057771454130739639166985555169487071875454314853639817620329904482135394511203406799612094264951285967697851669681250206628451165837375927960640322590300508493065320269697077607551289499817073966599088987421585239451776),
   (35, 21010929441059564383889286823076229244153723231979287928151757270528710351385781407272723114276010728338653582752525781120774348994770386033791293367672839717727948756767773088443015615635090780099217367401302853440347308488732465319282858508741097204624485275739751479233504789400942390159639978024),
   (52, 20929179821981040848110765031362115473409321674523825201832068979385577257081903399536165142274755637662206782345697554505684347483837966927999397583234732123678787381440433469541892108735143364564604051077711434724638792254699172639248596015164944571156385934061896030285602603339180205865142069284),
   (75, 5486145079744335469973865362442085466883599782673815378602767937579442460224164963932599624880807650696053393933259019193302570892026178509370807006508496890638020063461028458678710611339630936638221568763787493692942691127241448168721908805573864340213509684904925090511698147997524350089739011665035304),
   (78, 81770824881849517594799847575447221896060485822411287782893728139805228421332942168219464451087725764489292934066567404510102455989856015882849685596062108411458370310319622655267068285771524859751535788059384957509454894370349497295667533025542086165361058660863531240989952156624823567951986816)]

def columns := JRSeven.cols.map fun m =>
  (m.1, extra.foldr (fun a s => if a.2.testBit m.1 then 2^a.1 ||| s else s) m.2)

def flips : ℕ := 9045668757862882262733605244547734421056224131437104
def M (i : ℕ) := mask i columns
def H := I.image M

def column (x : ℕ) :=
  JRSeven.encode x (List.range 6) ||| (if x = 81 then missing else 0)

def side (i x : ℕ) := (column x).testBit i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma correct : JR11Code.Correct columns := by decide +kernel

-- Check all 175 coordinates simultaneously for each of the 171 points.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma observed : ∀ x ∈ D, JR11Code.observe flips (q x) columns = column x := by
  decide +kernel

lemma inj_q : Set.InjOn q (↑D : Set ℕ) :=
  fun x hx y hy => JRSeven.separated x hx y hy

lemma allowed : H ⊆ (range 169).powerset := by
  rintro U h
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (JR11Code.allowed correct i)

lemma read (i x : ℕ) (hx : x ∈ D) :
    q x ∈ cut (M i) ↔ side i x ≠ flips.testBit i := by
  have hp := (JRSeven.points x hx).2
  have hq := (JRSeven.pOk x hx).1
  have h := JR11Code.evenTest correct flips (q x) i (mem_filter.mp hp).2.2.1
    (by omega) columns (fun _ h => h) (List.pairwise_map.mp correct.2)
  rw [observed x hx] at h
  unfold cut M
  rw [mem_filter, and_iff_right hp, ← Nat.not_even_iff_odd, h]
  rfl

lemma retained {i : ℕ} (hi : i ∈ I) (hb : i ∉ B) :
    cut (M i) = (row i).image q ∨ cut (M i) = rowset \ (row i).image q := by
  have off : missing.testBit i = false := Bool.eq_false_iff.mpr
    (fun h => hb (mem_filter.mpr ⟨hi,h⟩))
  have sub : (row i).image q ⊆ rowset := by
    rw [← JRSeven.imageQ]
    exact image_mono _ (filter_subset _ _)
  have onQ (p : ℕ) (hp : p ∈ rowset) :
      p ∈ cut (M i) ↔ if flips.testBit i then p ∉ (row i).image q else p ∈ (row i).image q := by
    rw [← JRSeven.imageQ] at hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have e : q x ∈ (row i).image q ↔ x ∈ row i := by
      refine ⟨fun hm => ?_, mem_image_of_mem _⟩
      obtain ⟨y,hy,eq⟩ := mem_image.mp hm
      exact inj_q (mem_filter.mp hy).1 hx eq ▸ hy
    have b : side i x = (JRSeven.encode x (List.range 6)).testBit i := by
      unfold side column
      split <;> simp [Nat.testBit_or, off]
    rw [read i x hx, b, e, ← JRSeven.belongs x i hx]
    cases flips.testBit i <;> cases (JRSeven.encode x (List.range 6)).testBit i <;> decide
  cases h : flips.testBit i
  · left
    ext p
    by_cases hp : p ∈ rowset
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using onQ p hp
    · exact iff_of_false (fun h' => hp (mem_filter.mp h').1) (fun h' => hp (sub h'))
  · right
    ext p
    rw [mem_sdiff]
    by_cases hp : p ∈ rowset
    · rw [and_iff_right hp]
      simpa only [h, ↓reduceIte] using onQ p hp
    · exact iff_of_false (fun h' => hp (mem_filter.mp h').1) (fun h' => hp h'.1)

lemma many :
    166 ≤ (I.filter fun i => ∃ V ∈ H, cut V = (row i).image q ∨
      cut V = rowset \ (row i).image q).card := by
  have sub : B ⊆ I := filter_subset _ _
  have h : (I \ B).card = 166 := by rw [card_sdiff_of_subset sub, size_B, I, card_range]
  rw [← h]
  apply card_le_card
  intro i hi
  obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
  exact mem_filter.mpr ⟨hi, M i, mem_image_of_mem M hi, retained hi hb⟩

end JD03
