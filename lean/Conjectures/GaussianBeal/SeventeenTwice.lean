import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STF0
import Conjectures.GaussianBeal.SeventeenTwice.STF1
import Conjectures.GaussianBeal.SeventeenTwice.STF2
import Conjectures.GaussianBeal.SeventeenTwice.STF3
import Conjectures.GaussianBeal.SeventeenTwice.STF4
import Conjectures.GaussianBeal.SeventeenTwice.STF5
import Conjectures.GaussianBeal.SeventeenTwice.STF6
import Conjectures.GaussianBeal.SeventeenTwice.STF7
import Conjectures.GaussianBeal.SeventeenTwice.STF8
import Conjectures.GaussianBeal.SeventeenTwice.STF9
import Conjectures.GaussianBeal.SeventeenTwice.STF10
import Conjectures.GaussianBeal.SeventeenTwice.STF11
import Conjectures.GaussianBeal.SeventeenTwice.STF12
import Conjectures.GaussianBeal.SeventeenTwice.STF13
import Conjectures.GaussianBeal.SeventeenTwice.STF14
import Conjectures.GaussianBeal.SeventeenTwice.STF15
import Conjectures.GaussianBeal.SeventeenTwice.STF16
import Conjectures.GaussianBeal.SeventeenTwice.STF17
import Conjectures.GaussianBeal.SeventeenTwice.STF18
import Conjectures.GaussianBeal.SeventeenTwice.STF19
import Conjectures.GaussianBeal.SeventeenTwice.STF20
import Conjectures.GaussianBeal.SeventeenTwice.STF21
import Conjectures.GaussianBeal.SeventeenTwice.Cases00
import Conjectures.GaussianBeal.SeventeenTwice.Cases01
import Conjectures.GaussianBeal.SeventeenTwice.Cases02
import Conjectures.GaussianBeal.SeventeenTwice.Cases03
import Conjectures.GaussianBeal.SeventeenTwice.Cases04
import Conjectures.GaussianBeal.SeventeenTwice.Cases05
import Conjectures.GaussianBeal.SeventeenTwice.Cases06
import Conjectures.GaussianBeal.SeventeenTwice.Cases07
import Conjectures.GaussianBeal.SeventeenTwice.Cases08
import Conjectures.GaussianBeal.SeventeenTwice.Cases09
import Conjectures.GaussianBeal.SeventeenTwice.Cases10
import Conjectures.GaussianBeal.SeventeenTwice.Cases11
import Conjectures.GaussianBeal.SeventeenTwice.Cases12
import Conjectures.GaussianBeal.SeventeenTwice.Cases13
import Conjectures.GaussianBeal.SeventeenTwice.Cases14
import Conjectures.GaussianBeal.SeventeenTwice.Cases15
import Conjectures.GaussianBeal.SeventeenTwice.Cases16
import Conjectures.GaussianBeal.SeventeenTwice.Cases17
import Conjectures.GaussianBeal.SeventeenTwice.Cases18
import Conjectures.GaussianBeal.SeventeenTwice.Cases19
import Conjectures.GaussianBeal.SeventeenTwice.Cases20
import Conjectures.GaussianBeal.SeventeenTwice.Cases21
import Conjectures.GaussianBeal.SeventeenTwice.Cases22
import Conjectures.GaussianBeal.SeventeenTwice.Cases23
import Conjectures.GaussianBeal.SeventeenTwice.Cases24
import Conjectures.GaussianBeal.SeventeenTwice.Cases25
import Conjectures.GaussianBeal.SeventeenTwice.Cases26
import Conjectures.GaussianBeal.SeventeenTwice.Cases27
import Conjectures.GaussianBeal.SeventeenTwice.Cases28
import Conjectures.GaussianBeal.SeventeenTwice.Cases29
import Conjectures.GaussianBeal.SeventeenTwice.Cases30
import Conjectures.GaussianBeal.SeventeenTwice.Cases31
import Conjectures.GaussianBeal.SeventeenTwice.Cases32
import Conjectures.GaussianBeal.SeventeenTwice.Cases33
import Conjectures.GaussianBeal.SeventeenTwice.Cases34
import Conjectures.GaussianBeal.SeventeenTwice.Cases35
import Conjectures.GaussianBeal.SeventeenTwice.Cases36
import Conjectures.GaussianBeal.SeventeenTwice.Cases37
import Conjectures.GaussianBeal.SeventeenTwice.Cases38
import Conjectures.GaussianBeal.SeventeenTwice.Cases39
import Conjectures.GaussianBeal.SeventeenTwice.Cases40
import Conjectures.GaussianBeal.SeventeenTwice.Cases41
import Conjectures.GaussianBeal.SeventeenTwice.Cases42
import Conjectures.GaussianBeal.SeventeenTwice.Cases43
import Conjectures.GaussianBeal.SeventeenTwice.Cases44
import Conjectures.GaussianBeal.SeventeenTwice.Cases45
import Conjectures.GaussianBeal.SeventeenTwice.Cases46
import Conjectures.GaussianBeal.SeventeenTwice.Cases47
import Conjectures.GaussianBeal.SeventeenTwice.Cases48
import Conjectures.GaussianBeal.SeventeenTwice.Cases49
import Conjectures.GaussianBeal.SeventeenTwice.Cases50
import Conjectures.GaussianBeal.SeventeenTwice.Cases51
import Conjectures.GaussianBeal.SeventeenTwice.Cases52
import Conjectures.GaussianBeal.SeventeenTwice.Cases53
import Conjectures.GaussianBeal.SeventeenTwice.Cases54
import Conjectures.GaussianBeal.SeventeenTwice.Cases55
import Conjectures.GaussianBeal.SeventeenTwice.Cases56
import Conjectures.GaussianBeal.SeventeenTwice.Cases57
import Conjectures.GaussianBeal.SeventeenTwice.Cases58
import Conjectures.GaussianBeal.SeventeenTwice.Cases59
import Conjectures.GaussianBeal.SeventeenTwice.Cases60
import Conjectures.GaussianBeal.SeventeenTwice.Cases61
namespace ST.Cb
def clears (l : List G) : Prop := ∀ c ∈ l, ¬ bad c
lemma allDone : clears [] := by simp [clears]
lemma oneDone {l : List G} {z : G} (h : ¬ bad z) (t : clears l) : clears (z::l) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact h
  · exact t _ hc
lemma clears.join {a b : List G} (h : clears a) (k : clears b) : clears (a++b) :=
  fun z hz => (List.mem_append.mp hz).elim (h z) (k z)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block0 : clears [⟨21,17⟩,⟨27,1⟩,⟨25,11⟩,⟨23,19⟩,⟨29,7⟩,⟨29,11⟩,⟨31,1⟩,⟨27,17⟩,⟨27,19⟩,⟨33,1⟩,⟨33,3⟩,⟨25,25⟩] :=
  oneDone (done0 field0) (oneDone (done1 field1) (oneDone (done2 field2) (oneDone (done3 field3) (oneDone (done4 field4) (oneDone (done5 field5) (oneDone (done6 field6) (oneDone (done7 field7) (oneDone (done8 field8) (oneDone (done9 field9) (oneDone (done10 field10) (oneDone (done11 field11) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block12 : clears [⟨31,17⟩,⟨35,5⟩,⟨35,9⟩,⟨33,19⟩,⟨35,15⟩,⟨37,9⟩,⟨27,27⟩,⟨29,25⟩,⟨39,9⟩,⟨29,29⟩,⟨41,1⟩,⟨35,25⟩] :=
  oneDone (done12 field12) (oneDone (done13 field13) (oneDone (done14 field14) (oneDone (done15 field15) (oneDone (done16 field16) (oneDone (done17 field17) (oneDone (done18 field18) (oneDone (done19 field19) (oneDone (done20 field20) (oneDone (done21 field21) (oneDone (done22 field22) (oneDone (done23 field23) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block24 : clears [⟨41,13⟩,⟨43,1⟩,⟨37,23⟩,⟨43,7⟩,⟨35,27⟩,⟨41,17⟩,⟨43,11⟩,⟨45,1⟩,⟨37,27⟩,⟨41,21⟩,⟨39,27⟩,⟨45,15⟩] :=
  oneDone (done24 field24) (oneDone (done25 field25) (oneDone (done26 field26) (oneDone (done27 field27) (oneDone (done28 field28) (oneDone (done29 field29) (oneDone (done30 field30) (oneDone (done31 field31) (oneDone (done32 field32) (oneDone (done33 field33) (oneDone (done34 field34) (oneDone (done35 field35) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block36 : clears [⟨47,7⟩,⟨35,33⟩,⟨45,17⟩,⟨37,31⟩,⟨47,11⟩,⟨45,19⟩,⟨37,33⟩,⟨43,25⟩,⟨39,31⟩,⟨49,9⟩,⟨45,23⟩,⟨51,9⟩] :=
  oneDone (done36 field36) (oneDone (done37 field37) (oneDone (done38 field38) (oneDone (done39 field39) (oneDone (done40 field40) (oneDone (done41 field41) (oneDone (done42 field42) (oneDone (done43 field43) (oneDone (done44 field44) (oneDone (done45 field45) (oneDone (done46 field46) (oneDone (done47 field47) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block48 : clears [⟨43,29⟩,⟨49,17⟩,⟨49,19⟩,⟨47,25⟩,⟨53,5⟩,⟨53,7⟩,⟨39,37⟩,⟨51,17⟩,⟨53,9⟩,⟨49,23⟩,⟨53,11⟩,⟨53,15⟩] :=
  oneDone (done48 field48) (oneDone (done49 field49) (oneDone (done50 field50) (oneDone (done51 field51) (oneDone (done52 field52) (oneDone (done53 field53) (oneDone (done54 field54) (oneDone (done55 field55) (oneDone (done56 field56) (oneDone (done57 field57) (oneDone (done58 field58) (oneDone (done59 field59) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block60 : clears [⟨55,3⟩,⟨41,37⟩,⟨47,29⟩,⟨55,5⟩,⟨55,9⟩,⟨45,35⟩,⟨53,21⟩,⟨55,15⟩,⟨57,1⟩,⟨55,17⟩,⟨41,41⟩,⟨49,31⟩] :=
  oneDone (done60 field60) (oneDone (done61 field61) (oneDone (done62 field62) (oneDone (done63 field63) (oneDone (done64 field64) (oneDone (done65 field65) (oneDone (done66 field66) (oneDone (done67 field67) (oneDone (done68 field68) (oneDone (done69 field69) (oneDone (done70 field70) (oneDone (done71 field71) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block72 : clears [⟨43,39⟩,⟨57,11⟩,⟨45,37⟩,⟨53,27⟩,⟨57,17⟩,⟨43,43⟩,⟨55,27⟩,⟨49,37⟩,⟨53,31⟩,⟨59,17⟩,⟨61,7⟩,⟨61,9⟩] :=
  oneDone (done72 field72) (oneDone (done73 field73) (oneDone (done74 field74) (oneDone (done75 field75) (oneDone (done76 field76) (oneDone (done77 field77) (oneDone (done78 field78) (oneDone (done79 field79) (oneDone (done80 field80) (oneDone (done81 field81) (oneDone (done82 field82) (oneDone (done83 field83) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block84 : clears [⟨59,19⟩,⟨61,11⟩,⟨51,37⟩,⟨63,1⟩,⟨45,45⟩,⟨63,9⟩,⟨47,43⟩,⟨61,21⟩,⟨49,43⟩,⟨55,35⟩,⟨61,23⟩,⟨65,5⟩] :=
  oneDone (done84 field84) (oneDone (done85 field85) (oneDone (done86 field86) (oneDone (done87 field87) (oneDone (done88 field88) (oneDone (done89 field89) (oneDone (done90 field90) (oneDone (done91 field91) (oneDone (done92 field92) (oneDone (done93 field93) (oneDone (done94 field94) (oneDone (done95 field95) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block96 : clears [⟨63,17⟩,⟨65,7⟩,⟨53,39⟩,⟨63,19⟩,⟨57,33⟩,⟨61,25⟩,⟨65,11⟩,⟨55,37⟩,⟨65,13⟩,⟨47,47⟩,⟨51,43⟩,⟨61,27⟩] :=
  oneDone (done96 field96) (oneDone (done97 field97) (oneDone (done98 field98) (oneDone (done99 field99) (oneDone (done100 field100) (oneDone (done101 field101) (oneDone (done102 field102) (oneDone (done103 field103) (oneDone (done104 field104) (oneDone (done105 field105) (oneDone (done106 field106) (oneDone (done107 field107) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block108 : clears [⟨65,15⟩,⟨53,41⟩,⟨67,1⟩,⟨61,29⟩,⟨59,33⟩,⟨67,9⟩,⟨49,47⟩,⟨67,11⟩,⟨49,49⟩,⟨51,47⟩,⟨61,33⟩,⟨63,29⟩] :=
  oneDone (done108 field108) (oneDone (done109 field109) (oneDone (done110 field110) (oneDone (done111 field111) (oneDone (done112 field112) (oneDone (done113 field113) (oneDone (done114 field114) (oneDone (done115 field115) (oneDone (done116 field116) (oneDone (done117 field117) (oneDone (done118 field118) (oneDone (done119 field119) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block120 : clears [⟨69,7⟩,⟨53,45⟩,⟨59,37⟩,⟨65,25⟩,⟨67,19⟩,⟨55,45⟩,⟨69,17⟩,⟨71,3⟩,⟨65,29⟩,⟨71,5⟩,⟨69,19⟩,⟨71,9⟩] :=
  oneDone (done120 field120) (oneDone (done121 field121) (oneDone (done122 field122) (oneDone (done123 field123) (oneDone (done124 field124) (oneDone (done125 field125) (oneDone (done126 field126) (oneDone (done127 field127) (oneDone (done128 field128) (oneDone (done129 field129) (oneDone (done130 field130) (oneDone (done131 field131) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block132 : clears [⟨63,35⟩,⟨53,49⟩,⟨71,13⟩,⟨57,45⟩,⟨63,37⟩,⟨73,3⟩,⟨53,51⟩,⟨73,9⟩,⟨65,35⟩,⟨67,31⟩,⟨73,11⟩,⟨57,47⟩] :=
  oneDone (done132 field132) (oneDone (done133 field133) (oneDone (done134 field134) (oneDone (done135 field135) (oneDone (done136 field136) (oneDone (done137 field137) (oneDone (done138 field138) (oneDone (done139 field139) (oneDone (done140 field140) (oneDone (done141 field141) (oneDone (done142 field142) (oneDone (done143 field143) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block144 : clears [⟨61,43⟩,⟨71,23⟩,⟨57,49⟩,⟨63,41⟩,⟨75,5⟩,⟨75,7⟩,⟨71,27⟩,⟨73,21⟩,⟨65,41⟩,⟨61,47⟩,⟨77,1⟩,⟨55,55⟩] :=
  oneDone (done144 field144) (oneDone (done145 field145) (oneDone (done146 field146) (oneDone (done147 field147) (oneDone (done148 field148) (oneDone (done149 field149) (oneDone (done150 field150) (oneDone (done151 field151) (oneDone (done152 field152) (oneDone (done153 field153) (oneDone (done154 field154) (oneDone (done155 field155) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block156 : clears [⟨77,11⟩,⟨57,53⟩,⟨73,27⟩,⟨65,43⟩,⟨65,45⟩,⟨75,25⟩,⟨79,3⟩,⟨71,35⟩,⟨79,5⟩,⟨59,53⟩,⟨73,31⟩,⟨77,19⟩] :=
  oneDone (done156 field156) (oneDone (done157 field157) (oneDone (done158 field158) (oneDone (done159 field159) (oneDone (done160 field160) (oneDone (done161 field161) (oneDone (done162 field162) (oneDone (done163 field163) (oneDone (done164 field164) (oneDone (done165 field165) (oneDone (done166 field166) (oneDone (done167 field167) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block168 : clears [⟨79,7⟩,⟨79,11⟩,⟨63,49⟩,⟨77,21⟩,⟨71,37⟩,⟨79,13⟩,⟨65,47⟩,⟨77,23⟩,⟨61,53⟩,⟨79,17⟩,⟨71,39⟩,⟨81,1⟩] :=
  oneDone (done168 field168) (oneDone (done169 field169) (oneDone (done170 field170) (oneDone (done171 field171) (oneDone (done172 field172) (oneDone (done173 field173) (oneDone (done174 field174) (oneDone (done175 field175) (oneDone (done176 field176) (oneDone (done177 field177) (oneDone (done178 field178) (oneDone (done179 field179) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block180 : clears [⟨67,47⟩,⟨73,37⟩,⟨59,57⟩,⟨81,13⟩,⟨63,53⟩,⟨73,39⟩,⟨75,35⟩,⟨81,17⟩,⟨79,25⟩,⟨81,19⟩,⟨83,7⟩,⟨59,59⟩] :=
  oneDone (done180 field180) (oneDone (done181 field181) (oneDone (done182 field182) (oneDone (done183 field183) (oneDone (done184 field184) (oneDone (done185 field185) (oneDone (done186 field186) (oneDone (done187 field187) (oneDone (done188 field188) (oneDone (done189 field189) (oneDone (done190 field190) (oneDone (done191 field191) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block192 : clears [⟨63,55⟩,⟨75,37⟩,⟨73,41⟩,⟨83,11⟩,⟨65,53⟩,⟨71,45⟩,⟨79,29⟩,⟨77,35⟩,⟨65,55⟩,⟨71,47⟩,⟨83,19⟩,⟨85,5⟩] :=
  oneDone (done192 field192) (oneDone (done193 field193) (oneDone (done194 field194) (oneDone (done195 field195) (oneDone (done196 field196) (oneDone (done197 field197) (oneDone (done198 field198) (oneDone (done199 field199) (oneDone (done200 field200) (oneDone (done201 field201) (oneDone (done202 field202) (oneDone (done203 field203) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block204 : clears [⟨73,45⟩,⟨61,61⟩,⟨71,49⟩,⟨63,59⟩,⟨77,39⟩,⟨85,15⟩,⟨67,55⟩,⟨83,25⟩,⟨85,17⟩,⟨69,53⟩,⟨87,1⟩,⟨73,49⟩] :=
  oneDone (done204 field204) (oneDone (done205 field205) (oneDone (done206 field206) (oneDone (done207 field207) (oneDone (done208 field208) (oneDone (done209 field209) (oneDone (done210 field210) (oneDone (done211 field211) (oneDone (done212 field212) (oneDone (done213 field213) (oneDone (done214 field214) (oneDone (done215 field215) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block216 : clears [⟨83,29⟩,⟨69,55⟩,⟨81,35⟩,⟨71,53⟩,⟨83,31⟩,⟨85,25⟩,⟨79,41⟩,⟨89,1⟩,⟨73,51⟩,⟨81,37⟩,⟨87,19⟩,⟨89,3⟩] :=
  oneDone (done216 field216) (oneDone (done217 field217) (oneDone (done218 field218) (oneDone (done219 field219) (oneDone (done220 field220) (oneDone (done221 field221) (oneDone (done222 field222) (oneDone (done223 field223) (oneDone (done224 field224) (oneDone (done225 field225) (oneDone (done226 field226) (oneDone (done227 field227) (allDone))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma block228 : clears [⟨65,61⟩,⟨89,5⟩,⟨89,9⟩,⟨79,43⟩,⟨89,13⟩,⟨89,21⟩,⟨91,9⟩] :=
  oneDone (done228 field228) (oneDone (done229 field229) (oneDone (done230 field230) (oneDone (done231 field231) (oneDone (done232 field232) (oneDone (done233 field233) (oneDone (done234 field234) (allDone)))))))
set_option maxRecDepth 12000 in
lemma totalProof : clears reps := block0 |>.join block12 |>.join block24 |>.join block36 |>.join block48 |>.join block60 |>.join block72 |>.join block84 |>.join block96 |>.join block108 |>.join block120 |>.join block132 |>.join block144 |>.join block156 |>.join block168 |>.join block180 |>.join block192 |>.join block204 |>.join block216 |>.join block228
end ST.Cb
open ST ST.Cb in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.GaussianBeal.SeventeenTwice : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([730, 746, 890, 962, 1018, 1090, 1098, 1250, 1306, 1450, 1458, 1466, 1602, 1682, 1850, 1898, 1954, 1970, 2026, 2098, 2122, 2250, 2258, 2314, 2330, 2386, 2458, 2474, 2482, 2554, 2682, 2690, 2762, 2834, 2858, 2890, 2930, 3034, 3050, 3106, 3250, 3314, 3362, 3370, 3394, 3538, 3698, 3754, 3770, 3802, 3842, 3970, 4050, 4058, 4162, 4250, 4258, 4274, 4330, 4338, 4346, 4394, 4418, 4450, 4490, 4562, 4570, 4610, 4802, 4810, 4834, 4850, 5050, 5066, 5122, 5194, 5210, 5274, 5338, 5410, 5450, 5458, 5570, 5650, 5674, 5770, 5906, 5930, 6050, 6058, 6074, 6250, 6266, 6290, 6362, 6370, 6410, 6434, 6458, 6530, 6562, 6698, 6730, 6778, 6850, 6866, 6922, 6938, 6962, 6994, 7010, 7034, 7066, 7082, 7154, 7250, 7354, 7442, 7450, 7514, 7570, 7730, 7786, 7850, 7922, 7930, 7946, 8002, 8090, 8362] : List ℕ) →
    N b ≤ 25409468479949090007 →
    a ^ 3 + b ^ 5 ≠ c ^ 17) := by
  intro a b c N _ hB _ _ ha hb hc hs he
  obtain ⟨z,hz,hbad⟩ := ST.reduce c hc ⟨a,b,hB,hs,ha,hb,he⟩
  exact totalProof z hz hbad
