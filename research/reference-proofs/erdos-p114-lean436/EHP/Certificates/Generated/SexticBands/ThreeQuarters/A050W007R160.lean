module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Data

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private def r050_007_160Parts : List Piece :=
  [⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩]⟩]

private theorem r050_007_160 : Block grid 50 7 160 161 72 :=
  single grid 50 7 160 72 ⟨1310720000,⟨-501640000,-456600000⟩,⟨1210880000,1228640000⟩,⟨-180234000,-174507000⟩,⟨195651000,196434000⟩,⟨-19278000,-8433000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_160Parts (by decide +kernel)

private def r050_007_161Parts : List Piece :=
  [⟨8790016,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]

private theorem r050_007_161 : Block grid 50 7 161 162 69 :=
  single grid 50 7 161 69 ⟨1310720000,⟨-456720000,-411080000⟩,⟨1228520000,1244620000⟩,⟨-182109000,-176676000⟩,⟨195399000,196317000⟩,⟨-21678000,-10842000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_161Parts (by decide +kernel)

private def r050_007_162Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩]

private theorem r050_007_162 : Block grid 50 7 162 163 63 :=
  single grid 50 7 162 63 ⟨1310720000,⟨-411200000,-365000000⟩,⟨1244500000,1258900000⟩,⟨-183873000,-178740000⟩,⟨195120000,196167000⟩,⟨-24075000,-13251000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_162Parts (by decide +kernel)

private def r050_007_163Parts : List Piece :=
  [⟨8790016,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩]

private theorem r050_007_163 : Block grid 50 7 163 164 60 :=
  single grid 50 7 163 60 ⟨1310720000,⟨-365120000,-318400000⟩,⟨1258780000,1271480000⟩,⟨-185526000,-180696000⟩,⟨194808000,195990000⟩,⟨-26466000,-15657000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_163Parts (by decide +kernel)

private def r050_007_164Parts : List Piece :=
  [⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩]

private theorem r050_007_164 : Block grid 50 7 164 165 55 :=
  single grid 50 7 164 55 ⟨1310720000,⟨-318520000,-271400000⟩,⟨1271360000,1282360000⟩,⟨-187068000,-182541000⟩,⟨194469000,195783000⟩,⟨-28857000,-18060000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_164Parts (by decide +kernel)

private def r050_007_165Parts : List Piece :=
  [⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩]

private theorem r050_007_165 : Block grid 50 7 165 166 50 :=
  single grid 50 7 165 50 ⟨1310720000,⟨-271520000,-224020000⟩,⟨1282240000,1291480000⟩,⟨-188496000,-184278000⟩,⟨194100000,195546000⟩,⟨-31239000,-20460000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_165Parts (by decide +kernel)

private def r050_007_166Parts : List Piece :=
  [⟨17580032,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩]

private theorem r050_007_166 : Block grid 50 7 166 167 44 :=
  single grid 50 7 166 44 ⟨1310720000,⟨-224140000,-176320000⟩,⟨1291360000,1298840000⟩,⟨-189813000,-185904000⟩,⟨193704000,195282000⟩,⟨-33621000,-22860000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_166Parts (by decide +kernel)

private def r050_007_167Parts : List Piece :=
  [⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩]⟩]

private theorem r050_007_167 : Block grid 50 7 167 168 37 :=
  single grid 50 7 167 37 ⟨1310720000,⟨-176440000,-128400000⟩,⟨1298720000,1304460000⟩,⟨-191013000,-187416000⟩,⟨193275000,194985000⟩,⟨-35994000,-25254000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_167Parts (by decide +kernel)

private def r050_007_168Parts : List Piece :=
  [⟨17580032,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩]

private theorem r050_007_168 : Block grid 50 7 168 169 29 :=
  single grid 50 7 168 29 ⟨1310720000,⟨-128520000,-80300000⟩,⟨1304340000,1308300000⟩,⟨-192099000,-188817000⟩,⟨192819000,194661000⟩,⟨-38364000,-27645000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_168Parts (by decide +kernel)

private def r050_007_169Parts : List Piece :=
  [⟨70320128,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩]⟩]

private theorem r050_007_169 : Block grid 50 7 169 170 17 :=
  single grid 50 7 169 17 ⟨1310720000,⟨-80420000,-32100000⟩,⟨1308180000,1310380000⟩,⟨-193068000,-190104000⟩,⟨192336000,194307000⟩,⟨-40728000,-30030000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_169Parts (by decide +kernel)

private def r050_007_170Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_170 : Block grid 50 7 170 171 0 :=
  single grid 50 7 170 0 ⟨1310720000,⟨-32220000,16140000⟩,⟨1310260000,1310720000⟩,⟨-193923000,-191277000⟩,⟨191820000,193923000⟩,⟨-43086000,-32412000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_170Parts (by decide +kernel)

private def r050_007_171Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_171 : Block grid 50 7 171 172 0 :=
  single grid 50 7 171 0 ⟨1310720000,⟨16020000,64360000⟩,⟨1309080000,1310680000⟩,⟨-194661000,-192336000⟩,⟨191277000,193512000⟩,⟨-45435000,-34791000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_171Parts (by decide +kernel)

private def r050_007_172Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_172 : Block grid 50 7 172 173 0 :=
  single grid 50 7 172 0 ⟨1310720000,⟨64240000,112500000⟩,⟨1305820000,1309200000⟩,⟨-195282000,-193275000⟩,⟨190704000,193068000⟩,⟨-47778000,-37161000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_172Parts (by decide +kernel)

private def r050_007_173Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_173 : Block grid 50 7 173 174 0 :=
  single grid 50 7 173 0 ⟨1310720000,⟨112380000,160500000⟩,⟨1300800000,1305940000⟩,⟨-195783000,-194100000⟩,⟨190104000,192600000⟩,⟨-50115000,-39528000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_173Parts (by decide +kernel)

private def r050_007_174Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_174 : Block grid 50 7 174 175 0 :=
  single grid 50 7 174 0 ⟨1310720000,⟨160380000,208260000⟩,⟨1294000000,1300920000⟩,⟨-196167000,-194808000⟩,⟨189477000,192099000⟩,⟨-52446000,-41889000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_174Parts (by decide +kernel)

private def r050_007_175Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_175 : Block grid 50 7 175 176 0 :=
  single grid 50 7 175 0 ⟨1310720000,⟨208140000,255760000⟩,⟨1285460000,1294120000⟩,⟨-196434000,-195399000⟩,⟨188817000,191571000⟩,⟨-54768000,-44244000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_175Parts (by decide +kernel)

private def r050_007_176Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_176 : Block grid 50 7 176 177 0 :=
  single grid 50 7 176 0 ⟨1310720000,⟨255640000,302900000⟩,⟨1275180000,1285580000⟩,⟨-196581000,-195873000⟩,⟨188133000,191013000⟩,⟨-57081000,-46590000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_176Parts (by decide +kernel)

private def r050_007_177Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_177 : Block grid 50 7 177 178 0 :=
  single grid 50 7 177 0 ⟨1310720000,⟨302780000,349640000⟩,⟨1263180000,1275300000⟩,⟨-196608000,-196227000⟩,⟨187416000,190428000⟩,⟨-59385000,-48930000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_177Parts (by decide +kernel)

private def r050_007_178Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_178 : Block grid 50 7 178 179 0 :=
  single grid 50 7 178 0 ⟨1310720000,⟨349520000,395900000⟩,⟨1249440000,1263300000⟩,⟨-196608000,-196464000⟩,⟨186675000,189813000⟩,⟨-61680000,-51264000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_178Parts (by decide +kernel)

private def r050_007_179Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_179 : Block grid 50 7 179 180 0 :=
  single grid 50 7 179 0 ⟨1310720000,⟨395780000,441620000⟩,⟨1234040000,1249560000⟩,⟨-196608000,-196299000⟩,⟨185904000,189168000⟩,⟨-63966000,-53589000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_179Parts (by decide +kernel)

private def r050_007_180Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_180 : Block grid 50 7 180 181 0 :=
  single grid 50 7 180 0 ⟨1310720000,⟨441500000,486740000⟩,⟨1216940000,1234160000⟩,⟨-196602000,-195972000⟩,⟨185106000,188496000⟩,⟨-66243000,-55905000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_180Parts (by decide +kernel)

private def r050_007_181Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_181 : Block grid 50 7 181 182 0 :=
  single grid 50 7 181 0 ⟨1310720000,⟨486620000,531200000⟩,⟨1198200000,1217060000⟩,⟨-196482000,-195528000⟩,⟨184278000,187797000⟩,⟨-68508000,-58215000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_181Parts (by decide +kernel)

private def r050_007_182Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_182 : Block grid 50 7 182 183 0 :=
  single grid 50 7 182 0 ⟨1310720000,⟨531080000,574960000⟩,⟨1177840000,1198320000⟩,⟨-196245000,-194967000⟩,⟨183423000,187068000⟩,⟨-70767000,-60516000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_182Parts (by decide +kernel)

private def r050_007_183Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_183 : Block grid 50 7 183 184 0 :=
  single grid 50 7 183 0 ⟨1310720000,⟨574840000,617920000⟩,⟨1155880000,1177960000⟩,⟨-195891000,-194289000⟩,⟨182541000,186309000⟩,⟨-73011000,-62805000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_183Parts (by decide +kernel)

private def r050_007_184Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_184 : Block grid 50 7 184 185 0 :=
  single grid 50 7 184 0 ⟨1310720000,⟨617800000,660040000⟩,⟨1132360000,1156000000⟩,⟨-195417000,-193494000⟩,⟨181632000,185526000⟩,⟨-75246000,-65088000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_184Parts (by decide +kernel)

private def r050_007_185Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_185 : Block grid 50 7 185 186 0 :=
  single grid 50 7 185 0 ⟨1310720000,⟨659920000,701280000⟩,⟨1107300000,1132480000⟩,⟨-194826000,-192582000⟩,⟨180696000,184713000⟩,⟨-77469000,-67359000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_185Parts (by decide +kernel)

private def r050_007_186Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_186 : Block grid 50 7 186 187 0 :=
  single grid 50 7 186 0 ⟨1310720000,⟨701160000,741560000⟩,⟨1080740000,1107420000⟩,⟨-194118000,-191553000⟩,⟨179730000,183873000⟩,⟨-79680000,-69621000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_186Parts (by decide +kernel)

private def r050_007_187Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_187 : Block grid 50 7 187 188 0 :=
  single grid 50 7 187 0 ⟨1310720000,⟨741440000,780840000⟩,⟨1052720000,1080860000⟩,⟨-193293000,-190410000⟩,⟨178740000,183003000⟩,⟨-81882000,-71871000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_187Parts (by decide +kernel)

private def r050_007_188Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_188 : Block grid 50 7 188 189 0 :=
  single grid 50 7 188 0 ⟨1310720000,⟨780720000,819060000⟩,⟨1023260000,1052840000⟩,⟨-192354000,-189150000⟩,⟨177720000,182109000⟩,⟨-84069000,-74112000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_188Parts (by decide +kernel)

private def r050_007_189Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_189 : Block grid 50 7 189 190 0 :=
  single grid 50 7 189 0 ⟨1310720000,⟨818940000,856180000⟩,⟨992420000,1023380000⟩,⟨-191295000,-187779000⟩,⟨176676000,181185000⟩,⟨-86244000,-76341000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_189Parts (by decide +kernel)

private def r050_007_190Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_190 : Block grid 50 7 190 191 0 :=
  single grid 50 7 190 0 ⟨1310720000,⟨856060000,892120000⟩,⟨960240000,992540000⟩,⟨-190122000,-186291000⟩,⟨175605000,180234000⟩,⟨-88404000,-78558000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_190Parts (by decide +kernel)

private def r050_007_191Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r050_007_191 : Block grid 50 7 191 192 0 :=
  single grid 50 7 191 0 ⟨1310720000,⟨892000000,926860000⟩,⟨926740000,960360000⟩,⟨-188835000,-184695000⟩,⟨174507000,179256000⟩,⟨-90552000,-80766000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_191Parts (by decide +kernel)

private theorem partA050W007R160_0_0 : Block grid 50 7 160 162 141 :=
  SexticBands.join (i:=160) (j:=161) (k:=162) (u:=72) (v:=69) r050_007_160 r050_007_161

private theorem partA050W007R160_0_1 : Block grid 50 7 162 164 123 :=
  SexticBands.join (i:=162) (j:=163) (k:=164) (u:=63) (v:=60) r050_007_162 r050_007_163

private theorem partA050W007R160_0_2 : Block grid 50 7 164 166 105 :=
  SexticBands.join (i:=164) (j:=165) (k:=166) (u:=55) (v:=50) r050_007_164 r050_007_165

private theorem partA050W007R160_0_3 : Block grid 50 7 166 168 81 :=
  SexticBands.join (i:=166) (j:=167) (k:=168) (u:=44) (v:=37) r050_007_166 r050_007_167

private theorem partA050W007R160_0_4 : Block grid 50 7 168 170 46 :=
  SexticBands.join (i:=168) (j:=169) (k:=170) (u:=29) (v:=17) r050_007_168 r050_007_169

private theorem partA050W007R160_0_5 : Block grid 50 7 170 172 0 :=
  SexticBands.join (i:=170) (j:=171) (k:=172) (u:=0) (v:=0) r050_007_170 r050_007_171

private theorem partA050W007R160_0_6 : Block grid 50 7 172 174 0 :=
  SexticBands.join (i:=172) (j:=173) (k:=174) (u:=0) (v:=0) r050_007_172 r050_007_173

private theorem partA050W007R160_0_7 : Block grid 50 7 174 176 0 :=
  SexticBands.join (i:=174) (j:=175) (k:=176) (u:=0) (v:=0) r050_007_174 r050_007_175

private theorem partA050W007R160_0_8 : Block grid 50 7 176 178 0 :=
  SexticBands.join (i:=176) (j:=177) (k:=178) (u:=0) (v:=0) r050_007_176 r050_007_177

private theorem partA050W007R160_0_9 : Block grid 50 7 178 180 0 :=
  SexticBands.join (i:=178) (j:=179) (k:=180) (u:=0) (v:=0) r050_007_178 r050_007_179

private theorem partA050W007R160_0_10 : Block grid 50 7 180 182 0 :=
  SexticBands.join (i:=180) (j:=181) (k:=182) (u:=0) (v:=0) r050_007_180 r050_007_181

private theorem partA050W007R160_0_11 : Block grid 50 7 182 184 0 :=
  SexticBands.join (i:=182) (j:=183) (k:=184) (u:=0) (v:=0) r050_007_182 r050_007_183

private theorem partA050W007R160_0_12 : Block grid 50 7 184 186 0 :=
  SexticBands.join (i:=184) (j:=185) (k:=186) (u:=0) (v:=0) r050_007_184 r050_007_185

private theorem partA050W007R160_0_13 : Block grid 50 7 186 188 0 :=
  SexticBands.join (i:=186) (j:=187) (k:=188) (u:=0) (v:=0) r050_007_186 r050_007_187

private theorem partA050W007R160_0_14 : Block grid 50 7 188 190 0 :=
  SexticBands.join (i:=188) (j:=189) (k:=190) (u:=0) (v:=0) r050_007_188 r050_007_189

private theorem partA050W007R160_0_15 : Block grid 50 7 190 192 0 :=
  SexticBands.join (i:=190) (j:=191) (k:=192) (u:=0) (v:=0) r050_007_190 r050_007_191

private theorem partA050W007R160_1_0 : Block grid 50 7 160 164 264 :=
  SexticBands.join (i:=160) (j:=162) (k:=164) (u:=141) (v:=123) partA050W007R160_0_0 partA050W007R160_0_1

private theorem partA050W007R160_1_1 : Block grid 50 7 164 168 186 :=
  SexticBands.join (i:=164) (j:=166) (k:=168) (u:=105) (v:=81) partA050W007R160_0_2 partA050W007R160_0_3

private theorem partA050W007R160_1_2 : Block grid 50 7 168 172 46 :=
  SexticBands.join (i:=168) (j:=170) (k:=172) (u:=46) (v:=0) partA050W007R160_0_4 partA050W007R160_0_5

private theorem partA050W007R160_1_3 : Block grid 50 7 172 176 0 :=
  SexticBands.join (i:=172) (j:=174) (k:=176) (u:=0) (v:=0) partA050W007R160_0_6 partA050W007R160_0_7

private theorem partA050W007R160_1_4 : Block grid 50 7 176 180 0 :=
  SexticBands.join (i:=176) (j:=178) (k:=180) (u:=0) (v:=0) partA050W007R160_0_8 partA050W007R160_0_9

private theorem partA050W007R160_1_5 : Block grid 50 7 180 184 0 :=
  SexticBands.join (i:=180) (j:=182) (k:=184) (u:=0) (v:=0) partA050W007R160_0_10 partA050W007R160_0_11

private theorem partA050W007R160_1_6 : Block grid 50 7 184 188 0 :=
  SexticBands.join (i:=184) (j:=186) (k:=188) (u:=0) (v:=0) partA050W007R160_0_12 partA050W007R160_0_13

private theorem partA050W007R160_1_7 : Block grid 50 7 188 192 0 :=
  SexticBands.join (i:=188) (j:=190) (k:=192) (u:=0) (v:=0) partA050W007R160_0_14 partA050W007R160_0_15

private theorem partA050W007R160_2_0 : Block grid 50 7 160 168 450 :=
  SexticBands.join (i:=160) (j:=164) (k:=168) (u:=264) (v:=186) partA050W007R160_1_0 partA050W007R160_1_1

private theorem partA050W007R160_2_1 : Block grid 50 7 168 176 46 :=
  SexticBands.join (i:=168) (j:=172) (k:=176) (u:=46) (v:=0) partA050W007R160_1_2 partA050W007R160_1_3

private theorem partA050W007R160_2_2 : Block grid 50 7 176 184 0 :=
  SexticBands.join (i:=176) (j:=180) (k:=184) (u:=0) (v:=0) partA050W007R160_1_4 partA050W007R160_1_5

private theorem partA050W007R160_2_3 : Block grid 50 7 184 192 0 :=
  SexticBands.join (i:=184) (j:=188) (k:=192) (u:=0) (v:=0) partA050W007R160_1_6 partA050W007R160_1_7

private theorem partA050W007R160_3_0 : Block grid 50 7 160 176 496 :=
  SexticBands.join (i:=160) (j:=168) (k:=176) (u:=450) (v:=46) partA050W007R160_2_0 partA050W007R160_2_1

private theorem partA050W007R160_3_1 : Block grid 50 7 176 192 0 :=
  SexticBands.join (i:=176) (j:=184) (k:=192) (u:=0) (v:=0) partA050W007R160_2_2 partA050W007R160_2_3

private theorem partA050W007R160_4_0 : Block grid 50 7 160 192 496 :=
  SexticBands.join (i:=160) (j:=176) (k:=192) (u:=496) (v:=0) partA050W007R160_3_0 partA050W007R160_3_1

theorem blockA050W007R160 : Block grid 50 7 160 192 496 := partA050W007R160_4_0

end EHP.Certificates.SexticBands.ThreeQuarters
