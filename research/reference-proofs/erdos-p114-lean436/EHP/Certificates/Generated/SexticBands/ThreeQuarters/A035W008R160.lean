module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Data

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private def r035_008_160Parts : List Piece :=
  [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩]⟩]

private theorem r035_008_160 : Block grid 35 8 160 161 71 :=
  single grid 35 8 160 71 ⟨1310720000,⟨-501640000,-456600000⟩,⟨1210880000,1228640000⟩,⟨-172827000,-165447000⟩,⟨193050000,194985000⟩,⟨-37179000,-25254000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_160Parts (by decide +kernel)

private def r035_008_161Parts : List Piece :=
  [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]

private theorem r035_008_161 : Block grid 35 8 161 162 67 :=
  single grid 35 8 161 67 ⟨1310720000,⟨-456720000,-411080000⟩,⟨1228520000,1244620000⟩,⟨-175077000,-168003000⟩,⟨192582000,194661000⟩,⟨-39546000,-27645000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_161Parts (by decide +kernel)

private def r035_008_162Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩]

private theorem r035_008_162 : Block grid 35 8 162 163 63 :=
  single grid 35 8 162 63 ⟨1310720000,⟨-411200000,-365000000⟩,⟨1244500000,1258900000⟩,⟨-177219000,-170457000⟩,⟨192081000,194307000⟩,⟨-41907000,-30030000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_162Parts (by decide +kernel)

private def r035_008_163Parts : List Piece :=
  [⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩]

private theorem r035_008_163 : Block grid 35 8 163 164 59 :=
  single grid 35 8 163 59 ⟨1310720000,⟨-365120000,-318400000⟩,⟨1258780000,1271480000⟩,⟨-179256000,-172809000⟩,⟨191553000,193923000⟩,⟨-44262000,-32412000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_163Parts (by decide +kernel)

private def r035_008_164Parts : List Piece :=
  [⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩]

private theorem r035_008_164 : Block grid 35 8 164 165 54 :=
  single grid 35 8 164 54 ⟨1310720000,⟨-318520000,-271400000⟩,⟨1271360000,1282360000⟩,⟨-181185000,-175059000⟩,⟨190995000,193512000⟩,⟨-46608000,-34791000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_164Parts (by decide +kernel)

private def r035_008_165Parts : List Piece :=
  [⟨17580032,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩]

private theorem r035_008_165 : Block grid 35 8 165 166 49 :=
  single grid 35 8 165 49 ⟨1310720000,⟨-271520000,-224020000⟩,⟨1282240000,1291480000⟩,⟨-183003000,-177201000⟩,⟨190410000,193068000⟩,⟨-48948000,-37161000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_165Parts (by decide +kernel)

private def r035_008_166Parts : List Piece :=
  [⟨17580032,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩]

private theorem r035_008_166 : Block grid 35 8 166 167 44 :=
  single grid 35 8 166 44 ⟨1310720000,⟨-224140000,-176320000⟩,⟨1291360000,1298840000⟩,⟨-184713000,-179238000⟩,⟨189795000,192600000⟩,⟨-51282000,-39528000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_166Parts (by decide +kernel)

private def r035_008_167Parts : List Piece :=
  [⟨8790016,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩]

private theorem r035_008_167 : Block grid 35 8 167 168 37 :=
  single grid 35 8 167 37 ⟨1310720000,⟨-176440000,-128400000⟩,⟨1298720000,1304460000⟩,⟨-186309000,-181167000⟩,⟨189150000,192099000⟩,⟨-53607000,-41889000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_167Parts (by decide +kernel)

private def r035_008_168Parts : List Piece :=
  [⟨70320128,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩]⟩]

private theorem r035_008_168 : Block grid 35 8 168 169 28 :=
  single grid 35 8 168 28 ⟨1310720000,⟨-128520000,-80300000⟩,⟨1304340000,1308300000⟩,⟨-187797000,-182985000⟩,⟨188478000,191571000⟩,⟨-55923000,-44244000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_168Parts (by decide +kernel)

private def r035_008_169Parts : List Piece :=
  [⟨70320128,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩]⟩]

private theorem r035_008_169 : Block grid 35 8 169 170 17 :=
  single grid 35 8 169 17 ⟨1310720000,⟨-80420000,-32100000⟩,⟨1308180000,1310380000⟩,⟨-189168000,-184695000⟩,⟨187779000,191013000⟩,⟨-58233000,-46590000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_169Parts (by decide +kernel)

private def r035_008_170Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_170 : Block grid 35 8 170 171 0 :=
  single grid 35 8 170 0 ⟨1310720000,⟨-32220000,16140000⟩,⟨1310260000,1310720000⟩,⟨-190428000,-186291000⟩,⟨187050000,190428000⟩,⟨-60534000,-48930000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_170Parts (by decide +kernel)

private def r035_008_171Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_171 : Block grid 35 8 171 172 0 :=
  single grid 35 8 171 0 ⟨1310720000,⟨16020000,64360000⟩,⟨1309080000,1310680000⟩,⟨-191571000,-187779000⟩,⟨186291000,189813000⟩,⟨-62823000,-51264000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_171Parts (by decide +kernel)

private def r035_008_172Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_172 : Block grid 35 8 172 173 0 :=
  single grid 35 8 172 0 ⟨1310720000,⟨64240000,112500000⟩,⟨1305820000,1309200000⟩,⟨-192600000,-189150000⟩,⟨185508000,189168000⟩,⟨-65106000,-53589000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_172Parts (by decide +kernel)

private def r035_008_173Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_173 : Block grid 35 8 173 174 0 :=
  single grid 35 8 173 0 ⟨1310720000,⟨112380000,160500000⟩,⟨1300800000,1305940000⟩,⟨-193512000,-190410000⟩,⟨184695000,188496000⟩,⟨-67377000,-55905000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_173Parts (by decide +kernel)

private def r035_008_174Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_174 : Block grid 35 8 174 175 0 :=
  single grid 35 8 174 0 ⟨1310720000,⟨160380000,208260000⟩,⟨1294000000,1300920000⟩,⟨-194307000,-191553000⟩,⟨183855000,187797000⟩,⟨-69639000,-58215000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_174Parts (by decide +kernel)

private def r035_008_175Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_175 : Block grid 35 8 175 176 0 :=
  single grid 35 8 175 0 ⟨1310720000,⟨208140000,255760000⟩,⟨1285460000,1294120000⟩,⟨-194985000,-192582000⟩,⟨182985000,187068000⟩,⟨-71889000,-60516000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_175Parts (by decide +kernel)

private def r035_008_176Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_176 : Block grid 35 8 176 177 0 :=
  single grid 35 8 176 0 ⟨1310720000,⟨255640000,302900000⟩,⟨1275180000,1285580000⟩,⟨-195546000,-193494000⟩,⟨182091000,186309000⟩,⟨-74130000,-62805000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_176Parts (by decide +kernel)

private def r035_008_177Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_177 : Block grid 35 8 177 178 0 :=
  single grid 35 8 177 0 ⟨1310720000,⟨302780000,349640000⟩,⟨1263180000,1275300000⟩,⟨-195990000,-194289000⟩,⟨181167000,185526000⟩,⟨-76359000,-65088000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_177Parts (by decide +kernel)

private def r035_008_178Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_178 : Block grid 35 8 178 179 0 :=
  single grid 35 8 178 0 ⟨1310720000,⟨349520000,395900000⟩,⟨1249440000,1263300000⟩,⟨-196317000,-194967000⟩,⟨180216000,184713000⟩,⟨-78576000,-67359000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_178Parts (by decide +kernel)

private def r035_008_179Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_179 : Block grid 35 8 179 180 0 :=
  single grid 35 8 179 0 ⟨1310720000,⟨395780000,441620000⟩,⟨1234040000,1249560000⟩,⟨-196524000,-195528000⟩,⟨179238000,183873000⟩,⟨-80784000,-69621000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_179Parts (by decide +kernel)

private def r035_008_180Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_180 : Block grid 35 8 180 181 0 :=
  single grid 35 8 180 0 ⟨1310720000,⟨441500000,486740000⟩,⟨1216940000,1234160000⟩,⟨-196608000,-195972000⟩,⟨178233000,183003000⟩,⟨-82977000,-71871000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_180Parts (by decide +kernel)

private def r035_008_181Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_181 : Block grid 35 8 181 182 0 :=
  single grid 35 8 181 0 ⟨1310720000,⟨486620000,531200000⟩,⟨1198200000,1217060000⟩,⟨-196608000,-196299000⟩,⟨177201000,182109000⟩,⟨-85158000,-74112000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_181Parts (by decide +kernel)

private def r035_008_182Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_182 : Block grid 35 8 182 183 0 :=
  single grid 35 8 182 0 ⟨1310720000,⟨531080000,574960000⟩,⟨1177840000,1198320000⟩,⟨-196608000,-196416000⟩,⟨176145000,181185000⟩,⟨-87324000,-76341000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_182Parts (by decide +kernel)

private def r035_008_183Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_183 : Block grid 35 8 183 184 0 :=
  single grid 35 8 183 0 ⟨1310720000,⟨574840000,617920000⟩,⟨1155880000,1177960000⟩,⟨-196608000,-196149000⟩,⟨175059000,180234000⟩,⟨-89481000,-78558000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_183Parts (by decide +kernel)

private def r035_008_184Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_184 : Block grid 35 8 184 185 0 :=
  single grid 35 8 184 0 ⟨1310720000,⟨617800000,660040000⟩,⟨1132360000,1156000000⟩,⟨-196581000,-195765000⟩,⟨173949000,179256000⟩,⟨-91623000,-80766000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_184Parts (by decide +kernel)

private def r035_008_185Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_185 : Block grid 35 8 185 186 0 :=
  single grid 35 8 185 0 ⟨1310720000,⟨659920000,701280000⟩,⟨1107300000,1132480000⟩,⟨-196434000,-195264000⟩,⟨172809000,178251000⟩,⟨-93750000,-82959000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_185Parts (by decide +kernel)

private def r035_008_186Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_186 : Block grid 35 8 186 187 0 :=
  single grid 35 8 186 0 ⟨1310720000,⟨701160000,741560000⟩,⟨1080740000,1107420000⟩,⟨-196167000,-194643000⟩,⟨171648000,177219000⟩,⟨-95865000,-85140000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_186Parts (by decide +kernel)

private def r035_008_187Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_187 : Block grid 35 8 187 188 0 :=
  single grid 35 8 187 0 ⟨1310720000,⟨741440000,780840000⟩,⟨1052720000,1080860000⟩,⟨-195783000,-193905000⟩,⟨170457000,176163000⟩,⟨-97962000,-87306000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_187Parts (by decide +kernel)

private def r035_008_188Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_188 : Block grid 35 8 188 189 0 :=
  single grid 35 8 188 0 ⟨1310720000,⟨780720000,819060000⟩,⟨1023260000,1052840000⟩,⟨-195282000,-193050000⟩,⟨169242000,175077000⟩,⟨-100047000,-89463000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_188Parts (by decide +kernel)

private def r035_008_189Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_189 : Block grid 35 8 189 190 0 :=
  single grid 35 8 189 0 ⟨1310720000,⟨818940000,856180000⟩,⟨992420000,1023380000⟩,⟨-194661000,-192081000⟩,⟨168003000,173967000⟩,⟨-102117000,-91605000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_189Parts (by decide +kernel)

private def r035_008_190Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_190 : Block grid 35 8 190 191 0 :=
  single grid 35 8 190 0 ⟨1310720000,⟨856060000,892120000⟩,⟨960240000,992540000⟩,⟨-193923000,-190995000⟩,⟨166737000,172827000⟩,⟨-104172000,-93732000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_190Parts (by decide +kernel)

private def r035_008_191Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_191 : Block grid 35 8 191 192 0 :=
  single grid 35 8 191 0 ⟨1310720000,⟨892000000,926860000⟩,⟨926740000,960360000⟩,⟨-193068000,-189795000⟩,⟨165447000,171666000⟩,⟨-106209000,-95847000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_191Parts (by decide +kernel)

private theorem partA035W008R160_0_0 : Block grid 35 8 160 162 138 :=
  SexticBands.join (i:=160) (j:=161) (k:=162) (u:=71) (v:=67) r035_008_160 r035_008_161

private theorem partA035W008R160_0_1 : Block grid 35 8 162 164 122 :=
  SexticBands.join (i:=162) (j:=163) (k:=164) (u:=63) (v:=59) r035_008_162 r035_008_163

private theorem partA035W008R160_0_2 : Block grid 35 8 164 166 103 :=
  SexticBands.join (i:=164) (j:=165) (k:=166) (u:=54) (v:=49) r035_008_164 r035_008_165

private theorem partA035W008R160_0_3 : Block grid 35 8 166 168 81 :=
  SexticBands.join (i:=166) (j:=167) (k:=168) (u:=44) (v:=37) r035_008_166 r035_008_167

private theorem partA035W008R160_0_4 : Block grid 35 8 168 170 45 :=
  SexticBands.join (i:=168) (j:=169) (k:=170) (u:=28) (v:=17) r035_008_168 r035_008_169

private theorem partA035W008R160_0_5 : Block grid 35 8 170 172 0 :=
  SexticBands.join (i:=170) (j:=171) (k:=172) (u:=0) (v:=0) r035_008_170 r035_008_171

private theorem partA035W008R160_0_6 : Block grid 35 8 172 174 0 :=
  SexticBands.join (i:=172) (j:=173) (k:=174) (u:=0) (v:=0) r035_008_172 r035_008_173

private theorem partA035W008R160_0_7 : Block grid 35 8 174 176 0 :=
  SexticBands.join (i:=174) (j:=175) (k:=176) (u:=0) (v:=0) r035_008_174 r035_008_175

private theorem partA035W008R160_0_8 : Block grid 35 8 176 178 0 :=
  SexticBands.join (i:=176) (j:=177) (k:=178) (u:=0) (v:=0) r035_008_176 r035_008_177

private theorem partA035W008R160_0_9 : Block grid 35 8 178 180 0 :=
  SexticBands.join (i:=178) (j:=179) (k:=180) (u:=0) (v:=0) r035_008_178 r035_008_179

private theorem partA035W008R160_0_10 : Block grid 35 8 180 182 0 :=
  SexticBands.join (i:=180) (j:=181) (k:=182) (u:=0) (v:=0) r035_008_180 r035_008_181

private theorem partA035W008R160_0_11 : Block grid 35 8 182 184 0 :=
  SexticBands.join (i:=182) (j:=183) (k:=184) (u:=0) (v:=0) r035_008_182 r035_008_183

private theorem partA035W008R160_0_12 : Block grid 35 8 184 186 0 :=
  SexticBands.join (i:=184) (j:=185) (k:=186) (u:=0) (v:=0) r035_008_184 r035_008_185

private theorem partA035W008R160_0_13 : Block grid 35 8 186 188 0 :=
  SexticBands.join (i:=186) (j:=187) (k:=188) (u:=0) (v:=0) r035_008_186 r035_008_187

private theorem partA035W008R160_0_14 : Block grid 35 8 188 190 0 :=
  SexticBands.join (i:=188) (j:=189) (k:=190) (u:=0) (v:=0) r035_008_188 r035_008_189

private theorem partA035W008R160_0_15 : Block grid 35 8 190 192 0 :=
  SexticBands.join (i:=190) (j:=191) (k:=192) (u:=0) (v:=0) r035_008_190 r035_008_191

private theorem partA035W008R160_1_0 : Block grid 35 8 160 164 260 :=
  SexticBands.join (i:=160) (j:=162) (k:=164) (u:=138) (v:=122) partA035W008R160_0_0 partA035W008R160_0_1

private theorem partA035W008R160_1_1 : Block grid 35 8 164 168 184 :=
  SexticBands.join (i:=164) (j:=166) (k:=168) (u:=103) (v:=81) partA035W008R160_0_2 partA035W008R160_0_3

private theorem partA035W008R160_1_2 : Block grid 35 8 168 172 45 :=
  SexticBands.join (i:=168) (j:=170) (k:=172) (u:=45) (v:=0) partA035W008R160_0_4 partA035W008R160_0_5

private theorem partA035W008R160_1_3 : Block grid 35 8 172 176 0 :=
  SexticBands.join (i:=172) (j:=174) (k:=176) (u:=0) (v:=0) partA035W008R160_0_6 partA035W008R160_0_7

private theorem partA035W008R160_1_4 : Block grid 35 8 176 180 0 :=
  SexticBands.join (i:=176) (j:=178) (k:=180) (u:=0) (v:=0) partA035W008R160_0_8 partA035W008R160_0_9

private theorem partA035W008R160_1_5 : Block grid 35 8 180 184 0 :=
  SexticBands.join (i:=180) (j:=182) (k:=184) (u:=0) (v:=0) partA035W008R160_0_10 partA035W008R160_0_11

private theorem partA035W008R160_1_6 : Block grid 35 8 184 188 0 :=
  SexticBands.join (i:=184) (j:=186) (k:=188) (u:=0) (v:=0) partA035W008R160_0_12 partA035W008R160_0_13

private theorem partA035W008R160_1_7 : Block grid 35 8 188 192 0 :=
  SexticBands.join (i:=188) (j:=190) (k:=192) (u:=0) (v:=0) partA035W008R160_0_14 partA035W008R160_0_15

private theorem partA035W008R160_2_0 : Block grid 35 8 160 168 444 :=
  SexticBands.join (i:=160) (j:=164) (k:=168) (u:=260) (v:=184) partA035W008R160_1_0 partA035W008R160_1_1

private theorem partA035W008R160_2_1 : Block grid 35 8 168 176 45 :=
  SexticBands.join (i:=168) (j:=172) (k:=176) (u:=45) (v:=0) partA035W008R160_1_2 partA035W008R160_1_3

private theorem partA035W008R160_2_2 : Block grid 35 8 176 184 0 :=
  SexticBands.join (i:=176) (j:=180) (k:=184) (u:=0) (v:=0) partA035W008R160_1_4 partA035W008R160_1_5

private theorem partA035W008R160_2_3 : Block grid 35 8 184 192 0 :=
  SexticBands.join (i:=184) (j:=188) (k:=192) (u:=0) (v:=0) partA035W008R160_1_6 partA035W008R160_1_7

private theorem partA035W008R160_3_0 : Block grid 35 8 160 176 489 :=
  SexticBands.join (i:=160) (j:=168) (k:=176) (u:=444) (v:=45) partA035W008R160_2_0 partA035W008R160_2_1

private theorem partA035W008R160_3_1 : Block grid 35 8 176 192 0 :=
  SexticBands.join (i:=176) (j:=184) (k:=192) (u:=0) (v:=0) partA035W008R160_2_2 partA035W008R160_2_3

private theorem partA035W008R160_4_0 : Block grid 35 8 160 192 489 :=
  SexticBands.join (i:=160) (j:=176) (k:=192) (u:=489) (v:=0) partA035W008R160_3_0 partA035W008R160_3_1

theorem blockA035W008R160 : Block grid 35 8 160 192 489 := partA035W008R160_4_0

end EHP.Certificates.SexticBands.ThreeQuarters
