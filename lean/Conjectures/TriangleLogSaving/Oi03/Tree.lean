import Mathlib
import Conjectures.TriangleLogSaving.Oi03.Counting
import Conjectures.TriangleLogSaving.Oi03.Data
import Conjectures.TriangleLogSaving.Oi03.Half

/- ClassTree -/

namespace Orchard.Classify
open Finset Book
def parents := (List.range 26).map rowCode
def blocks := parents ++ [842613020948765283001310891465259069230181543055889, 95466527002501697377737993973376279586657133920264, 434246432195422187937946795361622271201176982161, 2253726960663736686962213629341981716388914833606929, 268919158954844093019944429784287385373374146627921, 1883144862891355883664421976331626461313292147312960, 94324182983823743224832754409857851830625248481802, 93639650293524451424773774901724413740864375886346, 268919289917193213008018338446593328129338969948324, 1883144993853790074244226119609789024349043551895588, 434374655610855676946513813240282696910685077668, 215577200521922620844133350112051987584069957634050, 198039192021599125008009347346419135769005261080590, 866676180649397873394887548529270368139581656975394, 843292160030435274271986062780931960351681476039313, 11806404954215773453639808645033337023804213362848, 385957960348709159014008543362395146478978347368512]
def bank := 0 :: (parents ++ candidates)
def allbits : ℕ := 2^171 - 1
def joinBits : List ℕ → ℕ
  | [] => 0
  | m :: L => m ||| joinBits L
def terminal (j u v : ℕ) : Bool :=
  ((u ||| v) % 2^171 != allbits) ||
  (apart u v && (u == bank[j]?.getD 0 || v == bank[j]?.getD 0))
def fork (g : ℕ → List ℕ → List ℕ → ℕ) (t h : ℕ) (L R : List ℕ) : ℕ :=
  let z := g t L (R.filter (apart h))
  if z == 0 then 0 else g z (L.filter (· != h)) R
def search : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, t, L, R =>
    let op := t % 512
    if op < 256 then
      if terminal op (joinBits L) (joinBits R) then t >>> 9 else 0
    else
      let h := blocks[(op - 256) / 2]?.getD 0
      if op % 2 == 0 then fork (search n) (t >>> 9) h L R
      else fork (search n) (t >>> 9) h R L
def seed : ℕ := 2^138
def guide : ℕ := 8194982597030443610025892670693971771195119559696291247885547943253245444483580546238767044622923809680662583374944028071986891661615196760597072965030021809542943184943308128907482343917551575966175754009484992071351111330075917213482892146571643334579437043257362695774598126671775389619143390044118927476912746105218680947550469739037194721185825368414095257943895781843593609009088742228680509545918490101055164950408740091619251657738943896830360931282267405281282241949531067317570484424798983749397593546321742223729261969474885692826273113923573700751238490440424993146465530074860091251836166312180455628212191711977348509232808860937866736294854629949213535078433570317380524633307093890352075202692451413435135282315999536696253009444444495750373807588757364618127539265025708745868009830481481281312032612364390324929386407744678101068268869104031606793226465954918996203303092760592264759056538366864827067634591328587458407474621929359936631315690185816596087403867497486774831642379911599153026164012272704316767326261910821307624013436621897051221825902706733864506095235295374912171342690797140460936104154382963499949841499426465500263296820834395897412975795287960478284585547398923615682338552078369620728419451577277625498997336616112510518117920748523103656641923984700119077372789223609676148779163135777439540712403422683859652198976110630576641752907081674734892773437820427559629854171036493648198360096112326481711568825898842467112357806852758213726630313954037707655015734860231791763785819237556624233546643269667282574555333242487204344896702950097341149504073453127439263917688852667048377480012360493585068956042884936649461990417042521028589661614600859728320051689762310981521603762427379441755197946703409593423904074775725965164109964727595531975610610162012892009377760315584136794830366552207008886460560474305115280677510144676435466675816261161186629183907560000430775436687283613454365389008220850881655164689352566067103892194194265583836354449292957751672327669865068604594125309904146062614788403122693792432641310895948178650899052368478701755234029033171378334071338716591815606514962535676617891282824276381958523086239670022741128715624160441593746398584473827892065759954289963554913816592762292253585169213275035797666387860634025133665674814111384619836910038404305932426761858851582679960904926380889816584716540998192583617898826273787477813715718124720053280095695009970460390023005556693962530760683612180120238644068874738503592368805465032696263361953052207895095175892247471478678406868822691084224997012049147870537348715664555510161106710746997277594227396043094324673020782250559433582437206120946341661379006298530843256303396021725886205047974593841615536260191627141689989800058709959836946184622648552073715401091687670018153839340517566251082771707095107305027920744596590297933105369811822141258791240126997714643202350183139528103180214069991836055497016804465437663258818258847092319033864786788854884341480617720828539845140844737524588519844426813963796146711350126429640946220107368016471242347518773427973373068860616194731585331690832322670131139206586963414053023174807010821298333875674840231588197951032288112377293566431561075101305072644925180369227268481489522635693955995537873342289430929827091516461372880619186324080718158386204334466435958344651739595950080460132423225664082478725905682048138351760652965256015418330694182014538860664852540371770597196290788010641780506453
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem searched : search 56 guide blocks (blocks.filter (apart seed)) ≠ 0 := by decide +kernel
end Orchard.Classify

/- ClassSound -/

namespace Orchard.Classify
open Finset Book

theorem cells_all : cells allbits = D := by
  ext i
  simp only [mem_cells, allbits, Nat.testBit_two_pow_sub_one, D, mem_range, decide_eq_true_eq, and_self]

def Covered (U : Finset ℕ) (L : List ℕ) :=
  ∀ x ∈ U, ∃ h ∈ L, x ∈ cells h ∧ cells h ⊆ U

def Listed (U : Finset ℕ) := ∃ h ∈ bank, U = cells h

theorem upper {U : Finset ℕ} {L : List ℕ} (a : Covered U L) : U ⊆ cells (joinBits L) := by
  intro x hx
  obtain ⟨m,hm,hx',-⟩ := a x hx
  clear a
  induction L with
  | nil => simp at hm
  | cons i L ih =>
    rw [joinBits, cells_or, mem_union]
    rcases List.mem_cons.mp hm with e | h
    · exact .inl (e ▸ hx')
    · exact .inr (ih h)

theorem miss {U : Finset ℕ} {L : List ℕ} {h : ℕ}
    (a : Covered U L) (b : ¬ cells h ⊆ U) : Covered U (L.filter (· != h)) := by
  intro x hx
  obtain ⟨m,hm,hmx,hs⟩ := a x hx
  have hn : m ≠ h := fun e => b (e ▸ hs)
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simpa using hn⟩,hmx,hs⟩

theorem avoid {U V : Finset ℕ} {L : List ℕ} {h : ℕ}
    (a : Covered V L) (b : cells h ⊆ U) (sep : Disjoint U V) : Covered V (L.filter (apart h)) := by
  intro x hx
  obtain ⟨m,hm,hmx,hs⟩ := a x hx
  have ht := (apart_iff h m).mpr (Disjoint.mono b hs sep)
  exact ⟨m,List.mem_filter.mpr ⟨hm,ht⟩,hmx,hs⟩

theorem leaf {U V : Finset ℕ} {u v j : ℕ}
    (eu : U ⊆ cells u) (ev : V ⊆ cells v) (both : U ∪ V = D)
    (ok : terminal j u v = true) : Listed U ∨ Listed V := by
  have h : cells (u ||| v) = cells allbits := by
    rw [cells_or,cells_all]
    exact Subset.antisymm (union_subset (small _) (small _))
      (by rw [← both]; exact union_subset_union eu ev)
  have e := (same _ _).mp h
  have hlt : allbits < 2^171 := by decide
  rw [Nat.mod_eq_of_lt hlt] at e
  simp only [terminal,e,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,apart_iff] at ok
  have hu : U = cells u := by
    refine Subset.antisymm eu ?_
    intro x hx
    have hd := small u hx
    rw [← both] at hd
    exact (mem_union.mp hd).resolve_right fun hV => disjoint_left.mp ok.1 hx (ev hV)
  have hv : V = cells v := by
    refine Subset.antisymm ev ?_
    intro x hx
    have hd := small v hx
    rw [← both] at hd
    exact (mem_union.mp hd).resolve_left fun hU => disjoint_left.mp ok.1 (eu hU) hx
  have hm : bank[j]?.getD 0 ∈ bank := by
    cases he : bank[j]? with
    | none => exact List.mem_cons_self ..
    | some m => exact List.mem_of_getElem? he
  rcases ok.2 with k | k
  · exact .inl ⟨_,hm,k ▸ hu⟩
  · exact .inr ⟨_,hm,k ▸ hv⟩

def Correct (g : ℕ → List ℕ → List ℕ → ℕ) :=
  ∀ (t : ℕ) {L R : List ℕ} {U V : Finset ℕ}, g t L R ≠ 0 →
    Covered U L → Covered V R → U ∪ V = D → Disjoint U V → Listed U ∨ Listed V

theorem fork_ok {g : ℕ → List ℕ → List ℕ → ℕ} (ig : Correct g) {t h : ℕ}
    {L R : List ℕ} {U V : Finset ℕ} (ok : fork g t h L R ≠ 0)
    (a : Covered U L) (b : Covered V R) (e : U ∪ V = D) (d : Disjoint U V) :
    Listed U ∨ Listed V := by
  simp only [fork,beq_iff_eq] at ok
  split at ok
  · exact (ok rfl).elim
  · rename_i nz
    by_cases q : cells h ⊆ U
    · exact ig t nz a (avoid b q d) e d
    · exact ig _ ok (miss a q) b e d

theorem search_ok (n : ℕ) : Correct (search n) := by
  induction n with
  | zero =>
    intro t L R U V ok
    exact (ok rfl).elim
  | succ n ih =>
    intro t L R U V ok a b e d
    rw [search] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · rename_i h
        exact leaf (upper a) (upper b) e h
      · exact (ok rfl).elim
    · split at ok
      · exact fork_ok ih ok a b e d
      · exact (fork_ok ih ok b a ((union_comm _ _).trans e) d.symm).symm

theorem tested {U V : Finset ℕ} (a : Covered U blocks) (b : Covered V blocks)
    (e : U ∪ V = D) (d : Disjoint U V) : Listed U ∨ Listed V := by
  have h : cells seed = {138} := by
    ext i
    simp only [mem_cells,seed,Nat.testBit_two_pow,D,mem_range,decide_eq_true_eq,mem_singleton]
    omega
  by_cases q : 138 ∈ U
  · have k : cells seed ⊆ U := by simpa [h] using q
    exact search_ok 56 guide searched a (avoid b k d) e d
  · have hv : 138 ∈ V := (mem_union.mp (show 138 ∈ U ∪ V by rw [e]; exact mem_range.mpr (by decide))).resolve_left q
    have k : cells seed ⊆ V := by simpa [h] using hv
    exact (search_ok 56 guide searched b (avoid a k d.symm) ((union_comm _ _).trans e) d.symm).symm
end Orchard.Classify

/- ClassCover -/

namespace Orchard.Classify
open Finset Book

def invBits (u : ℕ) := allbits ^^^ u
def pick (u : ℕ) (b : Bool) := if b then u else invBits u
def occurs (a b c k : ℕ) : Bool :=
  ((pick a (k.testBit 0) &&& pick b (k.testBit 1) &&& pick c (k.testBit 2)) % 2^171 != 0)
def vote (a b c : ℕ) := (a &&& b) ||| (a &&& c) ||| (b &&& c)
def can (x m : ℕ) := blocks.any fun h => h.testBit x && below h m
def clues (x a b c : ℕ) :=
  occurs a b c 0 && occurs a b c 1 && occurs a b c 2 && occurs a b c 4 && occurs a b c 7 &&
  can x a && can x b && can x c &&
  (occurs a b c 3 || can x (vote a b (invBits c))) &&
  (occurs a b c 5 || can x (vote a (invBits b) c)) &&
  (occurs a b c 6 || can x (vote (invBits a) b c))
def which (x j : ℕ) := (tape >>> (8 * (6*x+j))) % 256 - 1
def clueAt (x : ℕ) :=
  let i := which x 0
  let j := which x 1
  let k := which x 2
  decide (i < 26) && decide (j < 26) && decide (k < 26) &&
    clues x (rowCode i) (rowCode j) (rowCode k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem checked_clues : (List.range 171).all clueAt = true := by decide +kernel

theorem cells_inv (u : ℕ) : cells (invBits u) = D \ cells u := by
  ext x
  by_cases e : x ∈ D
  · have h : x < 171 := mem_range.mp e
    have k : allbits.testBit x = true := by
      rw [allbits,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h
    simp [mem_cells,invBits,Nat.testBit_xor,e,k]
  · simp [mem_cells,e]

theorem pick_spec {x : ℕ} (hx : x ∈ D) (u : ℕ) (b : Bool) :
    x ∈ cells (pick u b) ↔ (x ∈ cells u ↔ b = true) := by
  cases b <;> simp [pick,cells_inv,hx]

theorem occurs_iff (a b c k : ℕ) :
    occurs a b c k = true ↔ hit (cells a) (cells b) (cells c) k := by
  have nz (u : ℕ) : (u % 2^171 != 0) = true ↔ (cells u).Nonempty := by
    rw [nonempty_iff_ne_empty,←zero_c,ne_eq,same]
    simp
  rw [occurs,nz,cells_and,cells_and]
  constructor
  · rintro ⟨x,hx⟩
    have hd := small _ (mem_inter.mp hx).2
    rw [mem_inter,mem_inter,pick_spec hd,pick_spec hd,pick_spec hd] at hx
    exact ⟨x,hd,hx.1.1,hx.1.2,hx.2⟩
  · rintro ⟨x,hd,h1,h2,h3⟩
    exact ⟨x,by rw [mem_inter,mem_inter,pick_spec hd,pick_spec hd,pick_spec hd]; exact ⟨⟨h1,h2⟩,h3⟩⟩

theorem vote_spec (a b c : ℕ) : cells (vote a b c) = maj (cells a) (cells b) (cells c) := by
  simp only [vote,maj,cells_or,cells_and]

def Witness (x : ℕ) (U : Finset ℕ) := ∃ h ∈ blocks, x ∈ cells h ∧ mono (cells h) U

theorem witness {x m : ℕ} {U : Finset ℕ} (hx : x ∈ D) (hc : can x m = true)
    (hm : mono (cells m) U) : Witness x U := by
  obtain ⟨h,hh,he⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at he
  obtain ⟨hx',hs⟩ := he
  have hi := (below_iff _ _).mp hs
  exact ⟨h,hh,mem_cells.mpr ⟨hx,hx'⟩,hm.imp (hi.trans ·) (Disjoint.mono_left hi)⟩

theorem distinct {A B C : Finset ℕ} (a : hit A B C 1) (b : hit A B C 2) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  obtain ⟨x,_,u,v,w⟩ := a
  obtain ⟨y,_,_,z,t⟩ := b
  have xu := u.mpr (by decide)
  have yz := z.mpr (by decide)
  exact ⟨fun h => (by decide : ¬ (1:ℕ).testBit 1 = true) (v.mp (h ▸ xu)),
    fun h => (by decide : ¬ (1:ℕ).testBit 2 = true) (w.mp (h ▸ xu)),
    fun h => (by decide : ¬ (2:ℕ).testBit 2 = true) (t.mp (h ▸ yz))⟩

theorem inpool (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ wide) (i : ℕ) (hi : i ∈ P) :
    cells (rowCode i) ∈ B ∧ ¬U ⊆ cells (rowCode i) ∧ (cells (rowCode i)).card ≤ 85 := by
  rw [← rows i (par_sub hi)]
  have hk : i ∈ keep := by
    have h : i < 26 := mem_range.mp hi
    exact mem_sdiff.mpr ⟨par_sub hi,by simp [lost]; omega⟩
  exact ⟨mem_image_of_mem _ hk, (mem_filter.mp hu).2 i hi, parent_bound rows i hi⟩
end Orchard.Classify

/- Class3 -/

namespace Orchard
open Finset Book
namespace Classify

theorem witness_at (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ wide) (x : ℕ) (hx : x ∈ D) : Witness x U := by
  have h := List.all_eq_true.mp checked_clues x (List.mem_range.mpr (mem_range.mp hx))
  simp only [clueAt,clues,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    occurs_iff,and_assoc] at h
  obtain ⟨hi,hj,hk,h0,h1,h2,h4,h7,ca,cb,cc,h3,h5,h6⟩ := h
  obtain ⟨ha,ua,sa⟩ := inpool rows hu _ (mem_range.mpr hi)
  obtain ⟨hb,ub,sb⟩ := inpool rows hu _ (mem_range.mpr hj)
  obtain ⟨hc,uc,sc⟩ := inpool rows hu _ (mem_range.mpr hk)
  obtain ⟨ab,ac,bc⟩ := distinct h1 h2
  rcases tri_mono hu ha hb hc ab ac bc ua ub uc sa sb sc h0 h1 h2 h4 h7 with
    d | d | d | ⟨f,d⟩ | ⟨f,d⟩ | ⟨f,d⟩
  · exact witness hx ca d
  · exact witness hx cb d
  · exact witness hx cc d
  · exact witness hx (h3.resolve_left f) (by rw [vote_spec,cells_inv]; exact d)
  · exact witness hx (h5.resolve_left f) (by rw [vote_spec,cells_inv]; exact d)
  · exact witness hx (h6.resolve_left f) (by rw [vote_spec,cells_inv]; exact d)

theorem classification (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ wide) (sub : U ⊆ D) : ∃ m ∈ bank, U = cells m ∨ D \ U = cells m := by
  have a : Covered U blocks := by
    intro x hx
    obtain ⟨m,hm,j,h⟩ := witness_at rows hu x (sub hx)
    exact ⟨m,hm,j,h.resolve_right fun d => disjoint_left.mp d j hx⟩
  have b : Covered (D \ U) blocks := by
    intro x hx
    obtain ⟨dx,nx⟩ := mem_sdiff.mp hx
    obtain ⟨m,hm,j,h⟩ := witness_at rows hu x dx
    have d := h.resolve_left fun s => nx (s j)
    exact ⟨m,hm,j,fun y hy => mem_sdiff.mpr ⟨small m hy,disjoint_left.mp d hy⟩⟩
  rcases tested a b (union_sdiff_of_subset sub) disjoint_sdiff_self_right with
    ⟨m,hm,e⟩ | ⟨m,hm,e⟩
  · exact ⟨m,hm,.inl e⟩
  · exact ⟨m,hm,.inr e⟩

end Classify

open Classify in
theorem wide_only (rows : ∀ i ∈ I, r i = cells (rowCode i)) :
    wide ⊆ family := by
  classical
  intro U hu
  obtain ⟨hp,no⟩ := mem_filter.mp hu
  obtain ⟨hs,ne,sz,_⟩ := mem_filter.mp hp
  have sub := mem_powerset.mp hs
  have large : 85 < (D \ U).card := by
    rw [card_sdiff_of_subset sub,show D.card = 171 from card_range _]
    omega
  obtain ⟨m,hm,e⟩ := classification rows hu sub
  rcases List.mem_cons.mp hm with h | h
  · rw [h,zero_c] at e
    rcases e with k | k
    · exact (ne.ne_empty k).elim
    · rw [k,card_empty] at large
      omega
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have iP : i ∈ P := mem_range.mpr (List.mem_range.mp hi)
    rw [← rows i (par_sub iP)] at e
    rcases e with k | k
    · exact (no i iP k.subset).elim
    · rw [k] at large
      exact (not_lt_of_ge (parent_bound rows i iP) large).elim
  · rcases e with k | k
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,h,k.symm⟩)
    · have rev := Repair.bound m h
      rw [← k,Finset.sdiff_sdiff_eq_self sub] at rev
      exact (not_lt_of_ge sz rev).elim

end Orchard
