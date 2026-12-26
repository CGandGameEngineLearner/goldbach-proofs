import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Half
import Conjectures.TriangleLogSaving.Oi02.Ledger

namespace Orchard
open Finset
namespace Guard
open Orchard.Tilt Orchard.Book

def eligible (i : ℕ) := decide (i < 175 ∧ i ∉ lost)
def roof (j a b : ℕ) := rowCode a ||| rowCode b ||| rowCode j
def lock (h j x a b : ℕ) := decide (
    eligible j ∧ eligible a ∧ eligible b ∧
    rowCode a &&& rowCode j = 2^x ∧ rowCode b &&& rowCode j = 2^x ∧
    ¬ below (rowCode a) (roof j h b) ∧ ¬ below (rowCode b) (roof j h a))
def lo (w : ℕ) := w % 256
def mid (w : ℕ) := w / 256 % 256
def hi (w : ℕ) := w / 65536 % 256
def root (d : List ℕ) := lo (d.headD 0)
def gather {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | w::ws => 2^(f w) ||| gather f ws
def exc (x : ℕ) := if x = 126 then 2^0 ||| 2^12 else if x = 0 ∨ x = 12 then 2^126 else 0
def assist (h x l w : ℕ) := decide (
    lock h (mid w) (lo w) (hi w) (w / 16777216) ∧
    (roof (mid w) (hi w) (w / 16777216)).testBit x = false ∧
    ¬ below (rowCode (mid w)) l)
def step (h j x a b : ℕ) (ws : List ℕ) := decide (
    lock h j x a b ∧ ws.all (assist h x (roof j a b)) ∧
    below (rowCode h &&& roof j a b) (rowCode j ||| exc x ||| gather lo ws))
def slot (h j : ℕ) (d : List ℕ) :=
  step h j (root d) (mid (d.headD 0)) (hi (d.headD 0)) d.tail
def table (j : ℕ) : List (List ℕ) := (([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[[8036229],[269223]],[[67943],[268967]],[[8428667],[269729]],[[8491360],[269473]],[],[[8100177],[330665,43331922,43064672]],[[8497523],[336294]],[[8358477],[336038]],[[8234602],[402329]],[[8489277],[402073]],[[7776612],[398996,39015039,21974663,120137882]],[],[[8166510],[468899]],[[109641],[468643]],[[7841132],[469402]],[[7770181],[469146]],[[8691320],[535447]],[[199473],[535191]],[[9022578],[863653]],[[8751937],[863397]],[[10001763],[856996,195063882,195113078]],[],[[9609590],[930218]],[[8426834],[929962]],[[9481077],[930728]],[[8555846],[930472]],[[9676642],[996755]],[[7836211],[996499]],[[1412186,2377009256,162150516,2427138677],[997260]],[[8818216],[997004]],[[9087604],[1063317]],[[7637040],[1063061]],[[10134641],[1120139]],[[134176],[332171]],[[1279849],[1457542]],[[9936924],[1457286]],[[9805437],[1523613]],[[8363851],[1523357]],[[9742694],[1524112]],[[8299844],[1523856]],[[9611371],[1590172]],[[7907138],[1589916]],[[8889687],[1590650]],[[8693310],[1590394]],[[9350272],[924063]],[[202070,2242531615,28059465],[268703]],[[9285224],[1657243]],[[7646023],[1656987]],[[8101983],[19330]],[[104465,2056673544,2073632593],[19074]],[[8431709],[85389]],[[8226616],[85133]],[[1407059,1957382471,1974096468],[85895]],[[7703605],[85639]],[[8559445],[151946]],[[8759839],[151690]],[[7711316],[152447]],[[7900441],[152191]],[[8233295],[218514]],[[8296246],[218258]],[[7839054],[219025]],[[7704877],[218769]],[[9935692],[612737]],[[8033800],[612481]],[[10067041],[678818]],[[8231463],[678562]],[[9150302],[679311]],[[8292390],[679055]],[[9348672],[745340]],[[8621826],[745084]],[[9084517],[811401]],[[7768892],[811145]],[[9152856],[811912]],[[8685883],[811656]],[[1411191,178941039,179062400],[1205664]],[[9874012],[1205408]],[[8955760],[1118878,325806713,407192698,424233115]],[],[[9018713],[1272195]],[[7708452],[1271939]],[[9021512],[1272697]],[[8824602],[1272441]],[[9415279],[1338776]],[[1415248,2527749468],[1338520]],[[10133357],[1339286]],[[105279,326847071],[1339030]],[[9543754],[1405326]],[[8299561],[1405070]],[[9542467],[1405828]],[[7773729],[1405572]],[[9740823],[9411362],[9872943],[3770416],[4827975]],[[6922020],[10070053],[5738797],[5213237],[5417556]],[[9675535],[7577121],[6392636],[2723909],[2402660]],[[9940493],[9347372],[3510835],[1477175,173242393,965243952,172979509,170489413,221064357],[5676366],[2663788]],[[8887306],[5475609],[9806905],[4433730],[1396307,212760333,1235973191,1386902868,162278514]],[],[[5871112],[9413643],[9545010],[961609],[1744773]],[[9809412],[9086480],[9477411],[2070865],[4890719]],[[9938694],[9282318],[1542503],[2530414],[764798,2511239940,345078322]],[[9743369],[6003239],[5080888],[5546319],[2270826]],[[9674005],[6129702],[7447593],[5609270],[4302148]],[[1413644,2494332169,162234410],[1283630,178290689,262438441,2577563947,262241615],[9479988],[4169547],[2198093]],[[9216001],[1546272],[9153322],[3249490],[5023837],[1875067]],[[9346563],[10068523],[2328893],[1937760],[2140531]],[[10071067],[1545009],[9086010],[3378502],[5282645]],[[6262530],[8953861],[10136344],[1157211,1806140954,1168540734]],[[9478674],[6523195],[4564542],[922966,162432519,212566808,212632091,1370129695],[2793080]],[[9608211],[10003220],[9217309],[5351967],[2984769]],[[8891911],[9740054],[7055130],[3640872]],[[8826375],[7904266],[5078328],[4498775],[3973993]],[[8626181],[6127142],[3765296],[6727536],[1401975,61769479,44796714,11307378,145394292]],[[6521915],[2326845],[6989896],[6856025],[1539175],[2927730]],[[8103440],[1472311,963938352,56854843,53316417],[8561722],[2195277],[6332005],[3713652]],[[107038,343640592,394037607],[8432426],[6387260],[2983233],[6465880],[6070110]],[[8429569],[8758557],[5207349],[1390170,1219399016,78286703,850104437,78417536]],[[8168206],[5470233],[3375686],[4763240]],[[8494595],[3638824],[7840044],[6202944],[4631680]],[[6259458],[8037387],[7641890],[7121519]],[[8692242],[8101155],[8365876],[2717253],[3320693]],[[5731629],[8037682],[7510851],[7381066],[1933664]],[[1408780,27955968,28218628,2108462089],[8756243],[3503923],[4368491],[3187062]],[[109056,2075038980,343576882],[7774991],[8297749],[1540657],[3450722]],[[8236041],[8822550],[7643671],[4237670]],[[8105476],[7906361],[3244114],[4103805]],[[5863944],[1277742,61052948,94410524,2174916907,94673521],[7644719],[6662748]],[[8169222],[7843341],[4038684],[5602870],[5806924]],[[84753,343709446,1501206024,528193873],[8758036],[1540128],[1404240,11441933,61577752,61643035,1705678428],[3054947]],[[8563739],[7710757],[8495659],[2063185],[5938273]],[[8629016],[5995815],[7249773],[3843185]],[[7638818],[94015,175873315,226270318,226140037],[7508291],[5805900],[5276245]],[[7898890],[8753683],[5937505],[2522222],[1867899]],[[8295189],[8097827],[5666638],[6850905],[3053667]],[[8490499],[7566881],[6326885],[2786424],[4101501]],[[8819734],[6911268],[4161355],[6064990],[7248493],[1735301]],[[8424449],[8620037],[4036380],[7377226],[4881247]],[[7835180],[5537103],[3183222]],[[8687634],[7640087],[101150,175809547,175940366,259760223],[8493355]],[[8162574],[7770895],[8755220],[296809]],[[8032011],[7437865],[7902521],[8555066],[3840625]],[[8752157],[8032562],[4292164],[4491095],[2652012]],[[8096272],[7640623],[4555838],[6196800],[2260330]],[[8165126],[7046682],[8359988],[4421698],[3445602],[6719600]],[[7706917],[6981960],[1147739,1803986714,1166321214,2402660,2663788],[5013597],[4362859]],[[6458200],[2389604],[4232294],[2130291]],[[103168,2073406980,242920521],[5342495],[5403988],[6657628],[7114607],[3705460]],[[8624664],[8424234],[4813895],[3313781],[752766,2073406980,43297801]],[[8229897],[8558875],[2587209],[2918770],[4624000]],[],[[8099076],[8816391],[7837453],[4754792]]] : List (List (List ℕ)))[j]?).getD []
def entry (h j : ℕ) := decide (j < 175 ∧
    below (rowCode j) (gather root (table j)) ∧ (table j).all (slot h j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : (List.range 26).all (fun h => (children h).all (entry h)) := by decide +kernel

variable {X Y C U H : Finset ℕ} {x y h j a b : ℕ}

theorem trap (hu : U ∈ pool) (hx : X ∈ B) (hy : Y ∈ B) (hc : C ∈ B)
    (sub : U ⊆ H) (xin : x ∈ U) (miss : ¬ C ⊆ U)
    (e : X ∩ C = cells (2^x)) (f : Y ∩ C = cells (2^x))
    (vx : ¬ X ⊆ H ∪ Y ∪ C) (vy : ¬ Y ⊆ H ∪ X ∪ C) : U ⊆ X ∪ Y ∪ C := by
  classical
  intro t ht
  by_contra out
  obtain ⟨sd,_,_,n,ban⟩ := mem_filter.mp hu
  have dd := mem_powerset.mp sd
  have dx : x ∈ cells (2^x) := by simp [mem_cells,dd xin]
  obtain ⟨xx,xc⟩ := mem_inter.mp (e.symm ▸ dx : x ∈ X ∩ C)
  have xy := (mem_inter.mp (f.symm ▸ dx : x ∈ Y ∩ C)).1
  obtain ⟨u,ux,nu⟩ := not_subset.mp vx
  obtain ⟨v,vy,nv⟩ := not_subset.mp vy
  obtain ⟨q,qc,nq⟩ := not_subset.mp miss
  simp only [mem_union,not_or] at nu nv out
  have notin {Z : Finset ℕ} (ez : Z ∩ C = cells (2^x)) : q ∉ Z := by
    intro qz
    have w : q ∈ cells (2^x) := ez ▸ mem_inter.mpr ⟨qz,qc⟩
    have xq : x = q := by simpa [Nat.testBit_two_pow] using (mem_cells.mp w).2
    exact nq (xq ▸ xin)
  have ds : ∀ V ∈ B, V ⊆ D := by
    intro V hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact row_sub i
  have p0 : tag X Y C 0 t := by simp [tag,dd ht,out.1.1,out.1.2,out.2,Nat.testBit]
  have p7 : tag X Y C 7 x := by simp [tag,dd xin,xx,xy,xc,Nat.testBit]
  have p1 : tag X Y C 1 u := by simp [tag,ds X hx ux,ux,nu.1.2,nu.2,Nat.testBit]
  have p2 : tag X Y C 2 v := by simp [tag,ds Y hy vy,vy,nv.1.2,nv.2,Nat.testBit]
  have p4 : tag X Y C 4 q := by simp [tag,ds C hc qc,notin e,notin f,qc,Nat.testBit]
  have a0 : takeAt X Y C U 0 := ⟨t,ht,p0⟩
  have a7 : takeAt X Y C U 7 := ⟨x,xin,p7⟩
  have b1 : takeAt X Y C (D \ U) 1 := ⟨u,mem_sdiff.mpr ⟨p1.1,fun z => nu.1.1 (sub z)⟩,p1⟩
  have b2 : takeAt X Y C (D \ U) 2 := ⟨v,mem_sdiff.mpr ⟨p2.1,fun z => nv.1.1 (sub z)⟩,p2⟩
  have b4 : takeAt X Y C (D \ U) 4 := ⟨q,mem_sdiff.mpr ⟨p4.1,nq⟩,p4⟩
  have h7 : hit X Y C 7 := ⟨x,p7⟩
  obtain ⟨m,hm,mU,mX,mY,mC⟩ := Orchard.Tilt.join (base ⟨u,p1⟩ ⟨v,p2⟩ ⟨q,p4⟩ h7)
    (tilt a0 a7 a0 h7 (by decide)) (tilt b1 b2 b4 h7 (by decide))
  apply ban
  refine ⟨{U,X,Y,C}, mem_powersetCard.mpr ⟨?_,?_⟩, m, hm, ?_⟩
  · intro V hV
    simp at hV
    rcases hV with rfl|rfl|rfl|rfl <;> simp [hx,hy,hc]
  · have m : ∀ V ∈ B, U ≠ V := fun _ h e => n (e.symm ▸ h)
    have d : X ≠ Y := fun e => nu.1.2 (e ▸ ux)
    have g : X ≠ C := fun e => nu.2 (e ▸ ux)
    have l : Y ≠ C := fun e => nv.2 (e ▸ vy)
    simp [m X hx,m Y hy,m C hc,d,g,l]
  · intro V hV
    simp at hV
    rcases hV with rfl|rfl|rfl|rfl <;> assumption

theorem gather_mem {α : Type} {f : α → ℕ} {ws : List α} (hx : x ∈ cells (gather f ws)) :
    ∃ w ∈ ws, f w = x := by
  induction ws with
  | nil => simp [gather,zero_c] at hx
  | cons w ws ih =>
    rw [gather,cells_or,mem_union] at hx
    rcases hx with h|h
    · exact ⟨w,List.mem_cons_self .., by simpa [Nat.testBit_two_pow] using (mem_cells.mp h).2⟩
    obtain ⟨v,hv,e⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ hv,e⟩

theorem legal (good : eligible j) : j ∈ keep := by
  simpa [eligible,keep,I] using good

variable (rows : ∀ i ∈ I, r i = cells (rowCode i)) (hu : U ∈ pool)
    (hp : h ∈ P) (sub : U ⊆ r h)
include rows hu hp sub

theorem locked (cert : lock h j x a b) (xin : x ∈ U) (cut : ¬ cells (rowCode j) ⊆ U) :
    U ⊆ cells (roof j a b) := by
  simp only [lock,decide_eq_true_eq,below_iff,roof,cells_or] at cert
  obtain ⟨cj,ca,cb,e,f,va,vb⟩ := cert
  have toB : ∀ i, eligible i → cells (rowCode i) ∈ B := by
    intro i ci
    exact mem_image.mpr ⟨i,legal ci,rows i (mem_sdiff.mp (legal ci)).1⟩
  rw [roof,cells_or,cells_or]
  rw [rows h (par_sub hp)] at sub
  exact trap hu (toB a ca) (toB b cb) (toB j cj) sub xin cut
    (by rw [← cells_and,e]) (by rw [← cells_and,f]) va vb

theorem escaped {t : ℕ} {ws : List ℕ} (cert : step h j x a b ws)
    (xin : x ∈ U) (tin : t ∈ U) (out : t ∉ cells (rowCode j)) (cut : ¬ cells (rowCode j) ⊆ U) :
    t ∈ cells (exc x) := by
  simp only [step,decide_eq_true_eq,List.all_eq_true,below_iff,cells_and,cells_or] at cert
  obtain ⟨p,asst,s⟩ := cert
  have bound := locked rows hu hp sub p xin cut
  have th : t ∈ cells (rowCode h) := by rw [← rows h (par_sub hp)]; exact sub tin
  rcases mem_union.mp (s (mem_inter.mpr ⟨th,bound tin⟩)) with h1|h1
  · exact (mem_union.mp h1).resolve_left out
  obtain ⟨w,hw,rfl⟩ := gather_mem h1
  have e := asst w hw
  simp only [assist,decide_eq_true_eq,below_iff] at e
  obtain ⟨v,xx,zz⟩ := e
  have cut2 := fun h2 => zz (Subset.trans h2 bound)
  have w2 := locked rows hu hp sub v tin cut2
  exact False.elim (Bool.false_ne_true (xx ▸ (mem_cells.mp (w2 xin)).2))

theorem special (cert : entry h j) (xin : x ∈ U) (xc : x ∈ r j)
    (tin : y ∈ U) (out : y ∉ r j) (cut : ¬ r j ⊆ U) :
    (x = 126 ∧ (y = 0 ∨ y = 12)) ∨ (y = 126 ∧ (x = 0 ∨ x = 12)) := by
  simp only [entry,decide_eq_true_eq,below_iff,List.all_eq_true] at cert
  obtain ⟨ji,c,z⟩ := cert
  rw [rows j (mem_range.mpr ji)] at xc out cut
  obtain ⟨d,hd,rfl⟩ := gather_mem (c xc)
  have g := z d hd
  unfold slot at g
  have m := escaped rows hu hp sub g xin tin out cut
  unfold exc at m
  split_ifs at m with h1 h2
  · left
    refine ⟨h1,?_⟩
    rw [cells_or,mem_union] at m
    rcases m with l|l
    · left; symm; simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using (mem_cells.mp l).2
    · right; symm; simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using (mem_cells.mp l).2
  · exact .inr ⟨by symm; simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using (mem_cells.mp m).2,h2⟩
  · simp [zero_c] at m

end Guard

theorem only_nested (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ pool) (he : Even (U ∩ cells 2801127931249501565207138688332314796916282524200554).card)
    (h : ℕ) (hp : h ∈ P) (sub : U ⊆ r h) : nested h U := by
  refine ⟨sub,?_⟩
  intro j hj
  by_contra hn
  obtain ⟨a,b⟩ := not_or.mp hn
  obtain ⟨cut,d⟩ := not_or.mp b
  obtain ⟨x,xu,xj⟩ := not_disjoint_iff.mp d
  obtain ⟨y,yu,yj⟩ := not_subset.mp a
  have cert := List.all_eq_true.mp (List.all_eq_true.mp Guard.checked h
    (List.mem_range.mpr (mem_range.mp hp))) j hj
  have one : 126 ∈ U := by
    rcases Guard.special rows hu hp sub cert xu xj yu yj cut with w|w
    · exact w.1 ▸ xu
    · exact w.1 ▸ yu
  have tiny : ∀ z ∈ U, (z = 0 ∨ z = 12) ∨ z = 126 := by
    intro z hz
    by_cases zj : z ∈ r j
    · exact (Guard.special rows hu hp sub cert hz zj yu yj cut).elim
        (fun w => .inr w.1) (fun w => .inl w.2)
    · exact (Guard.special rows hu hp sub cert xu xj hz zj cut).elim
        (fun w => .inl w.2) (fun w => .inr w.1)
  let m : ℕ := 2801127931249501565207138688332314796916282524200554
  have e : U ∩ cells m = {126} := by
    ext z
    rw [mem_inter,mem_cells,mem_singleton]
    constructor
    · rintro ⟨hz,_,hbit⟩
      rcases tiny z hz with (rfl|rfl)|rfl
      · exact False.elim ((by decide : m.testBit 0 ≠ true) hbit)
      · exact False.elim ((by decide : m.testBit 12 ≠ true) hbit)
      · rfl
    · rintro rfl
      exact ⟨one,mem_range.mpr (by decide : 126 < 171),by decide⟩
  change Even (U ∩ cells m).card at he
  rw [e,card_singleton] at he
  exact (by decide : ¬ Even (1 : ℕ)) he

end Orchard
