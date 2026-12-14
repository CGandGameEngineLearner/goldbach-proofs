import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs12
import Conjectures.Goldbach.F8Direct.FixedTrigs13
import Conjectures.Goldbach.F8Direct.FixedTrigs14

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes8 : List Box := [
  ⟨⟨-39701352163, -39448321267⟩, ⟨-16957707342333, -16957534770117⟩⟩,
  ⟨⟨16262986454436, 16263234298341⟩, ⟨-4415122511592, -4414862607121⟩⟩,
  ⟨⟨8075728297276, 8076051554430⟩, ⟨14670798270654, 14670942376743⟩⟩,
  ⟨⟨-12545756191992, -12545590073426⟩, ⟨10935572038602, 10935706604368⟩⟩,
  ⟨⟨-13022892237368, -13022769939150⟩, ⟨-10196557753375, -10196470441190⟩⟩,
  ⟨⟨7860251506105, 7860528889810⟩, ⟨-14436497876678, -14436361478771⟩⟩,
  ⟨⟨15308605248015, 15308844541969⟩, ⟨5702884850556, 5703047397430⟩⟩,
  ⟨⟨-3828909970665, -3828725912236⟩, ⟨15778255225756, 15778437138450⟩⟩,
  ⟨⟨-15972941187846, -15972693792341⟩, ⟨-2295788655265, -2295500309768⟩⟩,
  ⟨⟨1128552809750, 1128805217002⟩, ⟨-15998886111357, -15998652484935⟩⟩,
  ⟨⟨15937402621600, 15937676003254⟩, ⟨333065107579, 333294683795⟩⟩,
  ⟨⟨95881381521, 96092471778⟩, ⟨15844002142517, 15844212841662⟩⟩,
  ⟨⟨-15747907577385, -15747609696885⟩, ⟨167776364818, 168073957874⟩⟩,
  ⟨⟨107427347499, 107897393905⟩, ⟨-15653593236283, -15653222956548⟩⟩,
  ⟨⟨15542912178932, 15543182629682⟩, ⟨720938086790, 721158975057⟩⟩,
  ⟨⟨-1660659693846, -1660447306638⟩, ⟨15377109731005, 15377288616014⟩⟩,
  ⟨⟨-15096819430159, -15096539870101⟩, ⟨-2908495034209, -2908259298821⟩⟩,
  ⟨⟨4434454873712, 4434648204491⟩, ⟨-14625339335753, -14625191093088⟩⟩,
  ⟨⟨13873955836053, 13874246351527⟩, ⟨6189405256847, 6189602281242⟩⟩,
  ⟨⟨-8096149583546, -8095977746064⟩, ⟨12748769166558, 12748875231036⟩⟩,
  ⟨⟨-11160337041725, -11160220248058⟩, ⟨-10042213177095, -10042142790532⟩⟩,
  ⟨⟨11876071208816, 11876295681613⟩, ⟨-9039531661032, -9039356070718⟩⟩,
  ⟨⟨6356279994125, 6356471707385⟩, ⟨13406959988085, 13407132077510⟩⟩,
  ⟨⟨-14412467570970, -14412239589815⟩, ⟨3141863034148, 3142062703398⟩⟩,
  ⟨⟨490329105722, 490457679716⟩, ⟨-14656850969299, -14656661818497⟩⟩
]

def chunkBox8 : Box := ⟨⟨5766297025897, 5772170128922⟩, ⟨-16209184400356, -16204381235527⟩⟩

private theorem chunk8_eq : sumBoxes chunkBoxes8 = chunkBox8 := by decide

private theorem pair_200 : Encloses ⟨⟨-39701352163, -39448321267⟩, ⟨-16957707342333, -16957534770117⟩⟩ (paired 200) := by
  let box1 : Box := ⟨mulBoundsE ⟨11481603785242, 11481603785243⟩ ⟨-190106734487042, -190104891853015⟩, negBoundsE (mulBoundsE ⟨11481603785242, 11481603785243⟩ ⟨207575723164577, 207576991019389⟩)⟩
  have h1 : Encloses box1 (value 601) := by
    exact endpoint_power_boxE (n := 601) (Nat.succ_pos 600)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig601.1 FixedTrigs.trig601.2
  let box2 : Box := ⟨mulBoundsE ⟨11472063605959, 11472063605960⟩ ⟨-189295091552176, -189290727431421⟩, negBoundsE (mulBoundsE ⟨11472063605959, 11472063605960⟩ ⟨-208319409263905, -208316443995035⟩)⟩
  have h2 : Encloses box2 (value 602) := by
    exact endpoint_power_boxE (n := 602) (Nat.succ_pos 601)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig602.1 FixedTrigs.trig602.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-39701352163, -39448321267⟩, ⟨-16957707342333, -16957534770117⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_201 : Encloses ⟨⟨16262986454436, 16263234298341⟩, ⟨-4415122511592, -4414862607121⟩⟩ (paired 201) := by
  let box1 : Box := ⟨mulBoundsE ⟨11453054374000, 11453054374001⟩ ⟨150091764859255, 150095913573974⟩, negBoundsE (mulBoundsE ⟨11453054374000, 11453054374001⟩ ⟨238116501536137, 238118743110721⟩)⟩
  have h1 : Encloses box1 (value 604) := by
    exact endpoint_power_boxE (n := 604) (Nat.succ_pos 603)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig604.1 FixedTrigs.trig604.2
  let box2 : Box := ⟨mulBoundsE ⟨11443585125276, 11443585125277⟩ ⟨-249802557904072, -249800613897811⟩, negBoundsE (mulBoundsE ⟨11443585125276, 11443585125277⟩ ⟨129718125040420, 129722274415612⟩)⟩
  have h2 : Encloses box2 (value 605) := by
    exact endpoint_power_boxE (n := 605) (Nat.succ_pos 604)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig605.1 FixedTrigs.trig605.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨16262986454436, 16263234298341⟩, ⟨-4415122511592, -4414862607121⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_202 : Encloses ⟨⟨8075728297276, 8076051554430⟩, ⟨14670798270654, 14670942376743⟩⟩ (paired 202) := by
  let box1 : Box := ⟨mulBoundsE ⟨11424716876456, 11424716876457⟩ ⟨267166039478348, 267166618573922⟩, negBoundsE (mulBoundsE ⟨11424716876456, 11424716876457⟩ ⟨-88602862658002, -88601145748311⟩)⟩
  have h1 : Encloses box1 (value 607) := by
    exact endpoint_power_boxE (n := 607) (Nat.succ_pos 606)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig607.1 FixedTrigs.trig607.2
  let box2 : Box := ⟨mulBoundsE ⟨11415317683687, 11415317683688⟩ ⟨68250098196030, 68257489387255⟩, negBoundsE (mulBoundsE ⟨11415317683687, 11415317683688⟩ ⟨273073398641365, 273075233636282⟩)⟩
  have h2 : Encloses box2 (value 608) := by
    exact endpoint_power_boxE (n := 608) (Nat.succ_pos 607)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig608.1 FixedTrigs.trig608.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8075728297276, 8076051554430⟩, ⟨14670798270654, 14670942376743⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_203 : Encloses ⟨⟨-12545756191992, -12545590073426⟩, ⟨10935572038602, 10935706604368⟩⟩ (paired 203) := by
  let box1 : Box := ⟨mulBoundsE ⟨11396588683897, 11396588683898⟩ ⟨-28787309565064, -28783362098034⟩, negBoundsE (mulBoundsE ⟨11396588683897, 11396588683898⟩ ⟨-279999453813401, -279998999582976⟩)⟩
  have h1 : Encloses box1 (value 610) := by
    exact endpoint_power_boxE (n := 610) (Nat.succ_pos 609)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig610.1 FixedTrigs.trig610.2
  let box2 : Box := ⟨mulBoundsE ⟨11387258687504, 11387258687505⟩ ⟨281300146319103, 281300301805195⟩, negBoundsE (mulBoundsE ⟨11387258687504, 11387258687505⟩ ⟨-9918413936626, -9915542286977⟩)⟩
  have h2 : Encloses box2 (value 611) := by
    exact endpoint_power_boxE (n := 611) (Nat.succ_pos 610)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig611.1 FixedTrigs.trig611.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-12545756191992, -12545590073426⟩, ⟨10935572038602, 10935706604368⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_204 : Encloses ⟨⟨-13022892237368, -13022769939150⟩, ⟨-10196557753375, -10196470441190⟩⟩ (paired 204) := by
  let box1 : Box := ⟨mulBoundsE ⟨11368667232350, 11368667232351⟩ ⟨-280306733683329, -280306528588306⟩, negBoundsE (mulBoundsE ⟨11368667232350, 11368667232351⟩ ⟨-25620272857535, -25618581731169⟩)⟩
  have h1 : Encloses box1 (value 613) := by
    exact endpoint_power_boxE (n := 613) (Nat.succ_pos 612)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig613.1 FixedTrigs.trig613.2
  let box2 : Box := ⟨mulBoundsE ⟨11359405587446, 11359405587447⟩ ⟨42156450447049, 42159275615121⟩, negBoundsE (mulBoundsE ⟨11359405587446, 11359405587447⟩ ⟨-278300212320957, -278299741315560⟩)⟩
  have h2 : Encloses box2 (value 614) := by
    exact endpoint_power_boxE (n := 614) (Nat.succ_pos 613)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig614.1 FixedTrigs.trig614.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-13022892237368, -13022769939150⟩, ⟨-10196557753375, -10196470441190⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_205 : Encloses ⟨⟨7860251506105, 7860528889810⟩, ⟨-14436497876678, -14436361478771⟩⟩ (paired 205) := by
  let box1 : Box := ⟨mulBoundsE ⟨11340950001597, 11340950001598⟩ ⟨-72577947361467, -72571628167858⟩, negBoundsE (mulBoundsE ⟨11340950001597, 11340950001598⟩ ⟨271956996947214, 271958668155700⟩)⟩
  have h1 : Encloses box1 (value 616) := by
    exact endpoint_power_boxE (n := 616) (Nat.succ_pos 615)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig616.1 FixedTrigs.trig616.2
  let box2 : Box := ⟨mulBoundsE ⟨11331755877669, 11331755877670⟩ ⟨-267881996889859, -267881431142379⟩, negBoundsE (mulBoundsE ⟨11331755877669, 11331755877670⟩ ⟨-86415843770130, -86414128280946⟩)⟩
  have h2 : Encloses box2 (value 617) := by
    exact endpoint_power_boxE (n := 617) (Nat.succ_pos 616)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig617.1 FixedTrigs.trig617.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7860251506105, 7860528889810⟩, ⟨-14436497876678, -14436361478771⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_206 : Encloses ⟨⟨15308605248015, 15308844541969⟩, ⟨5702884850556, 5703047397430⟩⟩ (paired 206) := by
  let box1 : Box := ⟨mulBoundsE ⟨11313434514226, 11313434514227⟩ ⟨258514670232458, 258515390549738⟩, negBoundsE (mulBoundsE ⟨11313434514226, 11313434514227⟩ ⟨111346075271808, 111347809517144⟩)⟩
  have h1 : Encloses box1 (value 619) := by
    exact endpoint_power_boxE (n := 619) (Nat.succ_pos 618)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig619.1 FixedTrigs.trig619.2
  let box2 : Box := ⟨mulBoundsE ⟨11304307094818, 11304307094819⟩ ⟨-122463031780838, -122457794308417⟩, negBoundsE (mulBoundsE ⟨11304307094818, 11304307094819⟩ ⟨253438402525531, 253440714264380⟩)⟩
  have h2 : Encloses box2 (value 620) := by
    exact endpoint_power_boxE (n := 620) (Nat.succ_pos 619)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig620.1 FixedTrigs.trig620.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨15308605248015, 15308844541969⟩, ⟨5702884850556, 5703047397430⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_207 : Encloses ⟨⟨-3828909970665, -3828725912236⟩, ⟨15778255225756, 15778437138450⟩⟩ (paired 207) := by
  let box1 : Box := ⟨mulBoundsE ⟨11286118334694, 11286118334695⟩ ⟨142083263990854, 142086209290876⟩, negBoundsE (mulBoundsE ⟨11286118334694, 11286118334695⟩ ⟨-242982424479305, -242980908264823⟩)⟩
  have h1 : Encloses box1 (value 622) := by
    exact endpoint_power_boxE (n := 622) (Nat.succ_pos 621)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig622.1 FixedTrigs.trig622.2
  let box2 : Box := ⟨mulBoundsE ⟨11277056817108, 11277056817109⟩ ⟨237765256684339, 237766903110058⟩, negBoundsE (mulBoundsE ⟨11277056817108, 11277056817109⟩ ⟨150648592625608, 150651615727730⟩)⟩
  have h2 : Encloses box2 (value 623) := by
    exact endpoint_power_boxE (n := 623) (Nat.succ_pos 622)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig623.1 FixedTrigs.trig623.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3828909970665, -3828725912236⟩, ⟨15778255225756, 15778437138450⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_208 : Encloses ⟨⟨-15972941187846, -15972693792341⟩, ⟨-2295788655265, -2295500309768⟩⟩ (paired 208) := by
  let box1 : Box := ⟨mulBoundsE ⟨11258999068426, 11258999068427⟩ ⟨-227722275555624, -227719105311343⟩, negBoundsE (mulBoundsE ⟨11258999068426, 11258999068427⟩ ⟨-165445864056339, -165440521338371⟩)⟩
  have h1 : Encloses box1 (value 625) := by
    exact endpoint_power_boxE (n := 625) (Nat.succ_pos 624)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig625.1 FixedTrigs.trig625.2
  let box2 : Box := ⟨mulBoundsE ⟨11250002663419, 11250002663420⟩ ⟨171735463221260, 171738480275281⟩, negBoundsE (mulBoundsE ⟨11250002663419, 11250002663420⟩ ⟨-223013434659848, -223011567248336⟩)⟩
  have h2 : Encloses box2 (value 626) := by
    exact endpoint_power_boxE (n := 626) (Nat.succ_pos 625)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig626.1 FixedTrigs.trig626.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-15972941187846, -15972693792341⟩, ⟨-2295788655265, -2295500309768⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_209 : Encloses ⟨⟨1128552809750, 1128805217002⟩, ⟨-15998886111357, -15998652484935⟩⟩ (paired 209) := by
  let box1 : Box := ⟨mulBoundsE ⟨11232074360930, 11232074360931⟩ ⟨-182285275352693, -182281005370574⟩, negBoundsE (mulBoundsE ⟨11232074360930, 11232074360931⟩ ⟨214477087259089, 214479881693481⟩)⟩
  have h1 : Encloses box1 (value 628) := by
    exact endpoint_power_boxE (n := 628) (Nat.succ_pos 627)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig628.1 FixedTrigs.trig628.2
  let box2 : Box := ⟨mulBoundsE ⟨11223142292431, 11223142292432⟩ ⟨-210736366647380, -210734309686220⟩, negBoundsE (mulBoundsE ⟨11223142292431, 11223142292432⟩ ⟨-186599444337225, -186596381674834⟩)⟩
  have h2 : Encloses box2 (value 629) := by
    exact endpoint_power_boxE (n := 629) (Nat.succ_pos 628)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig629.1 FixedTrigs.trig629.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨1128552809750, 1128805217002⟩, ⟨-15998886111357, -15998652484935⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_210 : Encloses ⟨⟨15937402621600, 15937676003254⟩, ⟨333065107579, 333294683795⟩⟩ (paired 210) := by
  let box1 : Box := ⟨mulBoundsE ⟨11205341896941, 11205341896942⟩ ⟨204460793059195, 204462087547850⟩, negBoundsE (mulBoundsE ⟨11205341896941, 11205341896942⟩ ⟨193451095179091, 193452944820847⟩)⟩
  have h1 : Encloses box1 (value 631) := by
    exact endpoint_power_boxE (n := 631) (Nat.succ_pos 630)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig631.1 FixedTrigs.trig631.2
  let box2 : Box := ⟨mulBoundsE ⟨11196473401767, 11196473401768⟩ ⟨-196042924154582, -196037346960437⟩, negBoundsE (mulBoundsE ⟨11196473401767, 11196473401768⟩ ⟨201979301869279, 201983222218963⟩)⟩
  have h2 : Encloses box2 (value 632) := by
    exact endpoint_power_boxE (n := 632) (Nat.succ_pos 631)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig632.1 FixedTrigs.trig632.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨15937402621600, 15937676003254⟩, ⟨333065107579, 333294683795⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_211 : Encloses ⟨⟨95881381521, 96092471778⟩, ⟨15844002142517, 15844212841662⟩⟩ (paired 211) := by
  let box1 : Box := ⟨mulBoundsE ⟨11178799399586, 11178799399587⟩ ⟨199636320493259, 199638537139899⟩, negBoundsE (mulBoundsE ⟨11178799399586, 11178799399587⟩ ⟨-198428018339283, -198424913434456⟩)⟩
  have h1 : Encloses box1 (value 634) := by
    exact endpoint_power_boxE (n := 634) (Nat.succ_pos 633)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig634.1 FixedTrigs.trig634.2
  let box2 : Box := ⟨mulBoundsE ⟨11169993727168, 11169993727169⟩ ⟨197374464722946, 197377565635723⟩, negBoundsE (mulBoundsE ⟨11169993727168, 11169993727169⟩ ⟨200674940886765, 200677142985387⟩)⟩
  have h2 : Encloses box2 (value 635) := by
    exact endpoint_power_boxE (n := 635) (Nat.succ_pos 634)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig635.1 FixedTrigs.trig635.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨95881381521, 96092471778⟩, ⟨15844002142517, 15844212841662⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_212 : Encloses ⟨⟨-15747907577385, -15747609696885⟩, ⟨167776364818, 168073957874⟩⟩ (paired 212) := by
  let box1 : Box := ⟨mulBoundsE ⟨11152444629563, 11152444629564⟩ ⟨-196762414695620, -196758012263509⟩, negBoundsE (mulBoundsE ⟨11152444629563, 11152444629564⟩ ⟨-201281418340041, -201278308748754⟩)⟩
  have h1 : Encloses box1 (value 637) := by
    exact endpoint_power_boxE (n := 637) (Nat.succ_pos 636)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig637.1 FixedTrigs.trig637.2
  let box2 : Box := ⟨mulBoundsE ⟨11143701041681, 11143701041682⟩ ⟨200851155923524, 200854274099924⟩, negBoundsE (mulBoundsE ⟨11143701041681, 11143701041682⟩ ⟨-197198429574960, -197194024803806⟩)⟩
  have h2 : Encloses box2 (value 638) := by
    exact endpoint_power_boxE (n := 638) (Nat.succ_pos 637)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig638.1 FixedTrigs.trig638.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-15747907577385, -15747609696885⟩, ⟨167776364818, 168073957874⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_213 : Encloses ⟨⟨107427347499, 107897393905⟩, ⟨-15653593236283, -15653222956548⟩⟩ (paired 213) := by
  let box1 : Box := ⟨mulBoundsE ⟨11126275384356, 11126275384357⟩ ⟨-198537166873807, -198526594633532⟩, negBoundsE (mulBoundsE ⟨11126275384356, 11126275384357⟩ ⟨199528841872220, 199536354198192⟩)⟩
  have h1 : Encloses box1 (value 640) := by
    exact endpoint_power_boxE (n := 640) (Nat.succ_pos 639)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig640.1 FixedTrigs.trig640.2
  let box2 : Box := ⟨mulBoundsE ⟨11117593154876, 11117593154877⟩ ⟨-201413376821156, -201412056693367⟩, negBoundsE (mulBoundsE ⟨11117593154876, 11117593154877⟩ ⟨-196625144954312, -196623288412960⟩)⟩
  have h2 : Encloses box2 (value 641) := by
    exact endpoint_power_boxE (n := 641) (Nat.succ_pos 640)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig641.1 FixedTrigs.trig641.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨107427347499, 107897393905⟩, ⟨-15653593236283, -15653222956548⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_214 : Encloses ⟨⟨15542912178932, 15543182629682⟩, ⟨720938086790, 721158975057⟩⟩ (paired 214) := by
  let box1 : Box := ⟨mulBoundsE ⟨11100289497455, 11100289497456⟩ ⟨206517889565339, 206519166515694⟩, negBoundsE (mulBoundsE ⟨11100289497455, 11100289497456⟩ ⟨191253520386872, 191255365394808⟩)⟩
  have h1 : Encloses box1 (value 643) := by
    exact endpoint_power_boxE (n := 643) (Nat.succ_pos 642)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig643.1 FixedTrigs.trig643.2
  let box2 : Box := ⟨mulBoundsE ⟨11091667912078, 11091667912079⟩ ⟨-187762061586208, -187756476258590⟩, negBoundsE (mulBoundsE ⟨11091667912078, 11091667912079⟩ ⟨209699386372777, 209703145446433⟩)⟩
  have h2 : Encloses box2 (value 644) := by
    exact endpoint_power_boxE (n := 644) (Nat.succ_pos 643)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig644.1 FixedTrigs.trig644.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨15542912178932, 15543182629682⟩, ⟨720938086790, 721158975057⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_215 : Encloses ⟨⟨-1660659693846, -1660447306638⟩, ⟨15377109731005, 15377288616014⟩⟩ (paired 215) := by
  let box1 : Box := ⟨mulBoundsE ⟨11074484837606, 11074484837607⟩ ⟨179044194794359, 179048450579316⟩, negBoundsE (mulBoundsE ⟨11074484837606, 11074484837607⟩ ⟨-217189253710295, -217186517716272⟩)⟩
  have h1 : Encloses box1 (value 646) := by
    exact endpoint_power_boxE (n := 646) (Nat.succ_pos 645)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig646.1 FixedTrigs.trig646.2
  let box2 : Box := ⟨mulBoundsE ⟨11065923193622, 11065923193623⟩ ⟨221422440336062, 221423583580694⟩, negBoundsE (mulBoundsE ⟨11065923193622, 11065923193623⟩ ⟨173780603062488, 173782415105469⟩)⟩
  have h2 : Encloses box2 (value 647) := by
    exact endpoint_power_boxE (n := 647) (Nat.succ_pos 646)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig647.1 FixedTrigs.trig647.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-1660659693846, -1660447306638⟩, ⟨15377109731005, 15377288616014⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_216 : Encloses ⟨⟨-15096819430159, -15096539870101⟩, ⟨-2908495034209, -2908259298821⟩⟩ (paired 216) := by
  let box1 : Box := ⟨mulBoundsE ⟨11048859308075, 11048859308076⟩ ⟨-230669736434510, -230667961742692⟩, negBoundsE (mulBoundsE ⟨11048859308075, 11048859308076⟩ ⟨-161308823924787, -161305774867335⟩)⟩
  have h1 : Encloses box1 (value 649) := by
    exact endpoint_power_boxE (n := 649) (Nat.succ_pos 648)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig649.1 FixedTrigs.trig649.2
  let box2 : Box := ⟨mulBoundsE ⟨11040356914120, 11040356914121⟩ ⟨154042153292887, 154047504645228⟩, negBoundsE (mulBoundsE ⟨11040356914120, 11040356914121⟩ ⟨-235582364260292, -235579405569245⟩)⟩
  have h2 : Encloses box2 (value 650) := by
    exact endpoint_power_boxE (n := 650) (Nat.succ_pos 649)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig650.1 FixedTrigs.trig650.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-15096819430159, -15096539870101⟩, ⟨-2908495034209, -2908259298821⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_217 : Encloses ⟨⟨4434454873712, 4434648204491⟩, ⟨-14625339335753, -14625191093088⟩⟩ (paired 217) := by
  let box1 : Box := ⟨mulBoundsE ⟨11023410845936, 11023410845937⟩ ⟨-137341441508167, -137337330443929⟩, negBoundsE (mulBoundsE ⟨11023410845936, 11023410845937⟩ ⟨245694027683518, 245696064268099⟩)⟩
  have h1 : Encloses box1 (value 652) := by
    exact endpoint_power_boxE (n := 652) (Nat.succ_pos 651)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig652.1 FixedTrigs.trig652.2
  let box2 : Box := ⟨mulBoundsE ⟨11014967021759, 11014967021760⟩ ⟨-250765010243757, -250764184110966⟩, negBoundsE (mulBoundsE ⟨11014967021759, 11014967021760⟩ ⟨-127849532956116, -127847782929008⟩)⟩
  have h2 : Encloses box2 (value 653) := by
    exact endpoint_power_boxE (n := 653) (Nat.succ_pos 652)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig653.1 FixedTrigs.trig653.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4434454873712, 4434648204491⟩, ⟨-14625339335753, -14625191093088⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_218 : Encloses ⟨⟨13873955836053, 13874246351527⟩, ⟨6189405256847, 6189602281242⟩⟩ (paired 218) := by
  let box1 : Box := ⟨mulBoundsE ⟨10998137421369, 10998137421370⟩ ⟨260551847448128, 260552974094595⟩, negBoundsE (mulBoundsE ⟨10998137421369, 10998137421370⟩ ⟨106490828627245, 106493713130598⟩)⟩
  have h1 : Encloses box1 (value 655) := by
    exact endpoint_power_boxE (n := 655) (Nat.succ_pos 654)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig655.1 FixedTrigs.trig655.2
  let box2 : Box := ⟨mulBoundsE ⟨10989751497602, 10989751497603⟩ ⟨-94602298719985, -94595985399555⟩, negBoundsE (mulBoundsE ⟨10989751497602, 10989751497603⟩ ⟨265101098298907, 265103257881116⟩)⟩
  have h2 : Encloses box2 (value 656) := by
    exact endpoint_power_boxE (n := 656) (Nat.succ_pos 655)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig656.1 FixedTrigs.trig656.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨13873955836053, 13874246351527⟩, ⟨6189405256847, 6189602281242⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_219 : Encloses ⟨⟨-8096149583546, -8095977746064⟩, ⟨12748769166558, 12748875231036⟩⟩ (paired 219) := by
  let box1 : Box := ⟨mulBoundsE ⟨10973037036982, 10973037036983⟩ ⟨68354887239840, 68358923847443⟩, negBoundsE (mulBoundsE ⟨10973037036982, 10973037036983⟩ ⟨-273049034600874, -273048011628341⟩)⟩
  have h1 : Encloses box1 (value 658) := by
    exact endpoint_power_boxE (n := 658) (Nat.succ_pos 657)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig658.1 FixedTrigs.trig658.2
  let box2 : Box := ⟨mulBoundsE ⟨10964708354919, 10964708354920⟩ ⟨276242655314309, 276243026879666⟩, negBoundsE (mulBoundsE ⟨10964708354919, 10964708354920⟩ ⟨54018177283207, 54019876314258⟩)⟩
  have h2 : Encloses box2 (value 659) := by
    exact endpoint_power_boxE (n := 659) (Nat.succ_pos 658)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig659.1 FixedTrigs.trig659.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-8096149583546, -8095977746064⟩, ⟨12748769166558, 12748875231036⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_220 : Encloses ⟨⟨-11160337041725, -11160220248058⟩, ⟨-10042213177095, -10042142790532⟩⟩ (paired 220) := by
  let box1 : Box := ⟨mulBoundsE ⟨10948107727148, 10948107727149⟩ ⟨-280533316448472, -280533126568639⟩, negBoundsE (mulBoundsE ⟨10948107727148, 10948107727149⟩ ⟨-23006804215991, -23005113528557⟩)⟩
  have h1 : Encloses box1 (value 661) := by
    exact endpoint_power_boxE (n := 661) (Nat.succ_pos 660)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig661.1 FixedTrigs.trig661.2
  let box2 : Box := ⟨mulBoundsE ⟨10939835638526, 10939835638527⟩ ⟨6400081867271, 6402896870177⟩, negBoundsE (mulBoundsE ⟨10939835638526, 10939835638527⟩ ⟨-281402233365399, -281402114330049⟩)⟩
  have h2 : Encloses box2 (value 662) := by
    exact endpoint_power_boxE (n := 662) (Nat.succ_pos 661)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig662.1 FixedTrigs.trig662.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11160337041725, -11160220248058⟩, ⟨-10042213177095, -10042142790532⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_221 : Encloses ⟨⟨11876071208816, 11876295681613⟩, ⟨-9039531661032, -9039356070718⟩⟩ (paired 221) := by
  let box1 : Box := ⟨mulBoundsE ⟨10923347557357, 10923347557358⟩ ⟨28729412509509, 28734487810356⟩, negBoundsE (mulBoundsE ⟨10923347557357, 10923347557358⟩ ⟨280004425558708, 280004994176494⟩)⟩
  have h1 : Encloses box1 (value 664) := by
    exact endpoint_power_boxE (n := 664) (Nat.succ_pos 663)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig664.1 FixedTrigs.trig664.2
  let box2 : Box := ⟨mulBoundsE ⟨10915131424147, 10915131424148⟩ ⟨-277504973183757, -277504263691685⟩, negBoundsE (mulBoundsE ⟨10915131424147, 10915131424148⟩ ⟨47107990315577, 47111949321402⟩)⟩
  have h2 : Encloses box2 (value 665) := by
    exact endpoint_power_boxE (n := 665) (Nat.succ_pos 664)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig665.1 FixedTrigs.trig665.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨11876071208816, 11876295681613⟩, ⟨-9039531661032, -9039356070718⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_222 : Encloses ⟨⟨6356279994125, 6356471707385⟩, ⟨13406959988085, 13407132077510⟩⟩ (paired 222) := by
  let box1 : Box := ⟨mulBoundsE ⟨10898754623589, 10898754623590⟩ ⟨268335511686047, 268336431424632⟩, negBoundsE (mulBoundsE ⟨10898754623589, 10898754623590⟩ ⟨-84995392092194, -84992476676946⟩)⟩
  have h1 : Encloses box1 (value 667) := by
    exact endpoint_power_boxE (n := 667) (Nat.succ_pos 666)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig667.1 FixedTrigs.trig667.2
  let box2 : Box := ⟨mulBoundsE ⟨10890593817785, 10890593817786⟩ ⟨104250072664978, 104254107199755⟩, negBoundsE (mulBoundsE ⟨10890593817785, 10890593817786⟩ ⟨261456046373156, 261457576544143⟩)⟩
  have h2 : Encloses box2 (value 668) := by
    exact endpoint_power_boxE (n := 668) (Nat.succ_pos 667)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig668.1 FixedTrigs.trig668.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6356279994125, 6356471707385⟩, ⟨13406959988085, 13407132077510⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_223 : Encloses ⟨⟨-14412467570970, -14412239589815⟩, ⟨3141863034148, 3142062703398⟩⟩ (paired 223) := by
  let box1 : Box := ⟨mulBoundsE ⟨10874327051696, 10874327051697⟩ ⟨-142653786675631, -142649660543243⟩, negBoundsE (mulBoundsE ⟨10874327051696, 10874327051697⟩ ⟨-242650289584592, -242648168405548⟩)⟩
  have h1 : Encloses box1 (value 670) := by
    exact endpoint_power_boxE (n := 670) (Nat.succ_pos 669)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig670.1 FixedTrigs.trig670.2
  let box2 : Box := ⟨mulBoundsE ⟨10866220955115, 10866220955116⟩ ⟨230573789239179, 230575565576760⟩, negBoundsE (mulBoundsE ⟨10866220955115, 10866220955116⟩ ⟨-161443405634568, -161440356230183⟩)⟩
  have h2 : Encloses box2 (value 671) := by
    exact endpoint_power_boxE (n := 671) (Nat.succ_pos 670)
      (sqrt_from_checked_block FixedSqrtTable.block13_checked (by
        simp only [FixedSqrtTable.block13, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig671.1 FixedTrigs.trig671.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-14412467570970, -14412239589815⟩, ⟨3141863034148, 3142062703398⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_224 : Encloses ⟨⟨490329105722, 490457679716⟩, ⟨-14656850969299, -14656661818497⟩⟩ (paired 224) := by
  let box1 : Box := ⟨mulBoundsE ⟨10850062996801, 10850062996802⟩ ⟨-200847686770494, -200846361929166⟩, negBoundsE (mulBoundsE ⟨10850062996801, 10850062996802⟩ ⟨197201094296278, 197202952123232⟩)⟩
  have h1 : Encloses box1 (value 673) := by
    exact endpoint_power_boxE (n := 673) (Nat.succ_pos 672)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig673.1 FixedTrigs.trig673.2
  let box2 : Box := ⟨mulBoundsE ⟨10842011000889, 10842011000890⟩ ⟨-213728545690922, -213726533541218⟩, negBoundsE (mulBoundsE ⟨10842011000889, 10842011000890⟩ ⟨-183164574485235, -183161523051585⟩)⟩
  have h2 : Encloses box2 (value 674) := by
    exact endpoint_power_boxE (n := 674) (Nat.succ_pos 673)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig674.1 FixedTrigs.trig674.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨490329105722, 490457679716⟩, ⟨-14656850969299, -14656661818497⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk8_list_sound : List.Forall₂ Encloses chunkBoxes8 ((List.range' 200 25).map paired) := by
  dsimp only [chunkBoxes8]
  refine List.Forall₂.cons pair_200 ?_
  refine List.Forall₂.cons pair_201 ?_
  refine List.Forall₂.cons pair_202 ?_
  refine List.Forall₂.cons pair_203 ?_
  refine List.Forall₂.cons pair_204 ?_
  refine List.Forall₂.cons pair_205 ?_
  refine List.Forall₂.cons pair_206 ?_
  refine List.Forall₂.cons pair_207 ?_
  refine List.Forall₂.cons pair_208 ?_
  refine List.Forall₂.cons pair_209 ?_
  refine List.Forall₂.cons pair_210 ?_
  refine List.Forall₂.cons pair_211 ?_
  refine List.Forall₂.cons pair_212 ?_
  refine List.Forall₂.cons pair_213 ?_
  refine List.Forall₂.cons pair_214 ?_
  refine List.Forall₂.cons pair_215 ?_
  refine List.Forall₂.cons pair_216 ?_
  refine List.Forall₂.cons pair_217 ?_
  refine List.Forall₂.cons pair_218 ?_
  refine List.Forall₂.cons pair_219 ?_
  refine List.Forall₂.cons pair_220 ?_
  refine List.Forall₂.cons pair_221 ?_
  refine List.Forall₂.cons pair_222 ?_
  refine List.Forall₂.cons pair_223 ?_
  refine List.Forall₂.cons pair_224 ?_
  exact List.Forall₂.nil

theorem chunk8_encloses : Encloses chunkBox8 (blockValue 200 25) := by
  rw [← chunk8_eq]
  exact sum_sound chunk8_list_sound

end F8Direct.FixedEndpoint