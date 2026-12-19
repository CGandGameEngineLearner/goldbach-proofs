module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Data

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private def r060_004_160Parts : List Piece :=
  [⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩]⟩]

private theorem r060_004_160 : Block grid 60 4 160 161 72 :=
  single grid 60 4 160 72 ⟨1310720000,⟨-501640000,-456600000⟩,⟨1210880000,1228640000⟩,⟨-183441000,-179730000⟩,⟨196464000,196608000⟩,⟨-7245000,9000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_160Parts (by decide +kernel)

private def r060_004_161Parts : List Piece :=
  [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]

private theorem r060_004_161 : Block grid 60 4 161 162 68 :=
  single grid 60 4 161 68 ⟨1310720000,⟨-456720000,-411080000⟩,⟨1228520000,1244620000⟩,⟨-185124000,-181632000⟩,⟨196362000,196602000⟩,⟨-9654000,-2403000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_161Parts (by decide +kernel)

private def r060_004_162Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩]

private theorem r060_004_162 : Block grid 60 4 162 163 64 :=
  single grid 60 4 162 64 ⟨1310720000,⟨-411200000,-365000000⟩,⟨1244500000,1258900000⟩,⟨-186693000,-183423000⟩,⟨196227000,196557000⟩,⟨-12063000,-4815000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_162Parts (by decide +kernel)

private def r060_004_163Parts : List Piece :=
  [⟨70320128,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩]

private theorem r060_004_163 : Block grid 60 4 163 164 59 :=
  single grid 60 4 163 59 ⟨1310720000,⟨-365120000,-318400000⟩,⟨1258780000,1271480000⟩,⟨-188151000,-185106000⟩,⟨196065000,196482000⟩,⟨-14472000,-7227000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_163Parts (by decide +kernel)

private def r060_004_164Parts : List Piece :=
  [⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,29⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩]

private theorem r060_004_164 : Block grid 60 4 164 165 55 :=
  single grid 60 4 164 55 ⟨1310720000,⟨-318520000,-271400000⟩,⟨1271360000,1282360000⟩,⟨-189495000,-186675000⟩,⟨195873000,196380000⟩,⟨-16875000,-9636000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_164Parts (by decide +kernel)

private def r060_004_165Parts : List Piece :=
  [⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,26⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩]

private theorem r060_004_165 : Block grid 60 4 165 166 50 :=
  single grid 60 4 165 50 ⟨1310720000,⟨-271520000,-224020000⟩,⟨1282240000,1291480000⟩,⟨-190722000,-188133000⟩,⟨195651000,196245000⟩,⟨-19278000,-12045000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_165Parts (by decide +kernel)

private def r060_004_166Parts : List Piece :=
  [⟨70320128,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩]⟩]

private theorem r060_004_166 : Block grid 60 4 166 167 43 :=
  single grid 60 4 166 43 ⟨1310720000,⟨-224140000,-176320000⟩,⟨1291360000,1298840000⟩,⟨-191838000,-189477000⟩,⟨195399000,196083000⟩,⟨-21678000,-14454000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_166Parts (by decide +kernel)

private def r060_004_167Parts : List Piece :=
  [⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩]⟩]

private theorem r060_004_167 : Block grid 60 4 167 168 37 :=
  single grid 60 4 167 37 ⟨1310720000,⟨-176440000,-128400000⟩,⟨1298720000,1304460000⟩,⟨-192837000,-190704000⟩,⟨195120000,195891000⟩,⟨-24075000,-16857000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_167Parts (by decide +kernel)

private def r060_004_168Parts : List Piece :=
  [⟨70320128,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩]⟩]

private theorem r060_004_168 : Block grid 60 4 168 169 28 :=
  single grid 60 4 168 28 ⟨1310720000,⟨-128520000,-80300000⟩,⟨1304340000,1308300000⟩,⟨-193722000,-191820000⟩,⟨194808000,195669000⟩,⟨-26466000,-19260000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_168Parts (by decide +kernel)

private def r060_004_169Parts : List Piece :=
  [⟨70320128,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩]⟩]

private theorem r060_004_169 : Block grid 60 4 169 170 18 :=
  single grid 60 4 169 18 ⟨1310720000,⟨-80420000,-32100000⟩,⟨1308180000,1310380000⟩,⟨-194487000,-192819000⟩,⟨194469000,195417000⟩,⟨-28857000,-21660000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_169Parts (by decide +kernel)

private def r060_004_170Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_170 : Block grid 60 4 170 171 0 :=
  single grid 60 4 170 0 ⟨1310720000,⟨-32220000,16140000⟩,⟨1310260000,1310720000⟩,⟨-195138000,-193704000⟩,⟨194100000,195138000⟩,⟨-31239000,-24057000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_170Parts (by decide +kernel)

private def r060_004_171Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_171 : Block grid 60 4 171 172 0 :=
  single grid 60 4 171 0 ⟨1310720000,⟨16020000,64360000⟩,⟨1309080000,1310680000⟩,⟨-195669000,-194469000⟩,⟨193704000,194826000⟩,⟨-33621000,-26448000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_171Parts (by decide +kernel)

private def r060_004_172Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_172 : Block grid 60 4 172 173 0 :=
  single grid 60 4 172 0 ⟨1310720000,⟨64240000,112500000⟩,⟨1305820000,1309200000⟩,⟨-196083000,-195120000⟩,⟨193275000,194487000⟩,⟨-35994000,-28839000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_172Parts (by decide +kernel)

private def r060_004_173Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_173 : Block grid 60 4 173 174 0 :=
  single grid 60 4 173 0 ⟨1310720000,⟨112380000,160500000⟩,⟨1300800000,1305940000⟩,⟨-196380000,-195651000⟩,⟨192819000,194118000⟩,⟨-38364000,-31221000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_173Parts (by decide +kernel)

private def r060_004_174Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_174 : Block grid 60 4 174 175 0 :=
  single grid 60 4 174 0 ⟨1310720000,⟨160380000,208260000⟩,⟨1294000000,1300920000⟩,⟨-196557000,-196065000⟩,⟨192336000,193722000⟩,⟨-40728000,-33603000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_174Parts (by decide +kernel)

private def r060_004_175Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_175 : Block grid 60 4 175 176 0 :=
  single grid 60 4 175 0 ⟨1310720000,⟨208140000,255760000⟩,⟨1285460000,1294120000⟩,⟨-196608000,-196362000⟩,⟨191820000,193293000⟩,⟨-43086000,-35976000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_175Parts (by decide +kernel)

private def r060_004_176Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_176 : Block grid 60 4 176 177 0 :=
  single grid 60 4 176 0 ⟨1310720000,⟨255640000,302900000⟩,⟨1275180000,1285580000⟩,⟨-196608000,-196539000⟩,⟨191277000,192837000⟩,⟨-45435000,-38346000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_176Parts (by decide +kernel)

private def r060_004_177Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_177 : Block grid 60 4 177 178 0 :=
  single grid 60 4 177 0 ⟨1310720000,⟨302780000,349640000⟩,⟨1263180000,1275300000⟩,⟨-196608000,-196362000⟩,⟨190704000,192354000⟩,⟨-47778000,-40710000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_177Parts (by decide +kernel)

private def r060_004_178Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_178 : Block grid 60 4 178 179 0 :=
  single grid 60 4 178 0 ⟨1310720000,⟨349520000,395900000⟩,⟨1249440000,1263300000⟩,⟨-196557000,-196065000⟩,⟨190104000,191838000⟩,⟨-50115000,-43068000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_178Parts (by decide +kernel)

private def r060_004_179Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_179 : Block grid 60 4 179 180 0 :=
  single grid 60 4 179 0 ⟨1310720000,⟨395780000,441620000⟩,⟨1234040000,1249560000⟩,⟨-196380000,-195651000⟩,⟨189477000,191295000⟩,⟨-52446000,-45417000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_179Parts (by decide +kernel)

private def r060_004_180Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_180 : Block grid 60 4 180 181 0 :=
  single grid 60 4 180 0 ⟨1310720000,⟨441500000,486740000⟩,⟨1216940000,1234160000⟩,⟨-196083000,-195120000⟩,⟨188817000,190722000⟩,⟨-54768000,-47760000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_180Parts (by decide +kernel)

private def r060_004_181Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_181 : Block grid 60 4 181 182 0 :=
  single grid 60 4 181 0 ⟨1310720000,⟨486620000,531200000⟩,⟨1198200000,1217060000⟩,⟨-195669000,-194469000⟩,⟨188133000,190122000⟩,⟨-57081000,-50097000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_181Parts (by decide +kernel)

private def r060_004_182Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_182 : Block grid 60 4 182 183 0 :=
  single grid 60 4 182 0 ⟨1310720000,⟨531080000,574960000⟩,⟨1177840000,1198320000⟩,⟨-195138000,-193704000⟩,⟨187416000,189495000⟩,⟨-59385000,-52428000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_182Parts (by decide +kernel)

private def r060_004_183Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_183 : Block grid 60 4 183 184 0 :=
  single grid 60 4 183 0 ⟨1310720000,⟨574840000,617920000⟩,⟨1155880000,1177960000⟩,⟨-194487000,-192819000⟩,⟨186675000,188835000⟩,⟨-61680000,-54750000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_183Parts (by decide +kernel)

private def r060_004_184Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_184 : Block grid 60 4 184 185 0 :=
  single grid 60 4 184 0 ⟨1310720000,⟨617800000,660040000⟩,⟨1132360000,1156000000⟩,⟨-193722000,-191820000⟩,⟨185904000,188151000⟩,⟨-63966000,-57063000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_184Parts (by decide +kernel)

private def r060_004_185Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_185 : Block grid 60 4 185 186 0 :=
  single grid 60 4 185 0 ⟨1310720000,⟨659920000,701280000⟩,⟨1107300000,1132480000⟩,⟨-192837000,-190704000⟩,⟨185106000,187434000⟩,⟨-66243000,-59367000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_185Parts (by decide +kernel)

private def r060_004_186Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_186 : Block grid 60 4 186 187 0 :=
  single grid 60 4 186 0 ⟨1310720000,⟨701160000,741560000⟩,⟨1080740000,1107420000⟩,⟨-191838000,-189477000⟩,⟨184278000,186693000⟩,⟨-68508000,-61662000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_186Parts (by decide +kernel)

private def r060_004_187Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_187 : Block grid 60 4 187 188 0 :=
  single grid 60 4 187 0 ⟨1310720000,⟨741440000,780840000⟩,⟨1052720000,1080860000⟩,⟨-190722000,-188133000⟩,⟨183423000,185922000⟩,⟨-70767000,-63948000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_187Parts (by decide +kernel)

private def r060_004_188Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_188 : Block grid 60 4 188 189 0 :=
  single grid 60 4 188 0 ⟨1310720000,⟨780720000,819060000⟩,⟨1023260000,1052840000⟩,⟨-189495000,-186675000⟩,⟨182541000,185124000⟩,⟨-73011000,-66225000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_188Parts (by decide +kernel)

private def r060_004_189Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_189 : Block grid 60 4 189 190 0 :=
  single grid 60 4 189 0 ⟨1310720000,⟨818940000,856180000⟩,⟨992420000,1023380000⟩,⟨-188151000,-185106000⟩,⟨181632000,184296000⟩,⟨-75246000,-68490000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_189Parts (by decide +kernel)

private def r060_004_190Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_190 : Block grid 60 4 190 191 0 :=
  single grid 60 4 190 0 ⟨1310720000,⟨856060000,892120000⟩,⟨960240000,992540000⟩,⟨-186693000,-183423000⟩,⟨180696000,183441000⟩,⟨-77469000,-70749000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_190Parts (by decide +kernel)

private def r060_004_191Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r060_004_191 : Block grid 60 4 191 192 0 :=
  single grid 60 4 191 0 ⟨1310720000,⟨892000000,926860000⟩,⟨926740000,960360000⟩,⟨-185124000,-181632000⟩,⟨179730000,182559000⟩,⟨-79680000,-72993000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_191Parts (by decide +kernel)

private theorem partA060W004R160_0_0 : Block grid 60 4 160 162 140 :=
  SexticBands.join (i:=160) (j:=161) (k:=162) (u:=72) (v:=68) r060_004_160 r060_004_161

private theorem partA060W004R160_0_1 : Block grid 60 4 162 164 123 :=
  SexticBands.join (i:=162) (j:=163) (k:=164) (u:=64) (v:=59) r060_004_162 r060_004_163

private theorem partA060W004R160_0_2 : Block grid 60 4 164 166 105 :=
  SexticBands.join (i:=164) (j:=165) (k:=166) (u:=55) (v:=50) r060_004_164 r060_004_165

private theorem partA060W004R160_0_3 : Block grid 60 4 166 168 80 :=
  SexticBands.join (i:=166) (j:=167) (k:=168) (u:=43) (v:=37) r060_004_166 r060_004_167

private theorem partA060W004R160_0_4 : Block grid 60 4 168 170 46 :=
  SexticBands.join (i:=168) (j:=169) (k:=170) (u:=28) (v:=18) r060_004_168 r060_004_169

private theorem partA060W004R160_0_5 : Block grid 60 4 170 172 0 :=
  SexticBands.join (i:=170) (j:=171) (k:=172) (u:=0) (v:=0) r060_004_170 r060_004_171

private theorem partA060W004R160_0_6 : Block grid 60 4 172 174 0 :=
  SexticBands.join (i:=172) (j:=173) (k:=174) (u:=0) (v:=0) r060_004_172 r060_004_173

private theorem partA060W004R160_0_7 : Block grid 60 4 174 176 0 :=
  SexticBands.join (i:=174) (j:=175) (k:=176) (u:=0) (v:=0) r060_004_174 r060_004_175

private theorem partA060W004R160_0_8 : Block grid 60 4 176 178 0 :=
  SexticBands.join (i:=176) (j:=177) (k:=178) (u:=0) (v:=0) r060_004_176 r060_004_177

private theorem partA060W004R160_0_9 : Block grid 60 4 178 180 0 :=
  SexticBands.join (i:=178) (j:=179) (k:=180) (u:=0) (v:=0) r060_004_178 r060_004_179

private theorem partA060W004R160_0_10 : Block grid 60 4 180 182 0 :=
  SexticBands.join (i:=180) (j:=181) (k:=182) (u:=0) (v:=0) r060_004_180 r060_004_181

private theorem partA060W004R160_0_11 : Block grid 60 4 182 184 0 :=
  SexticBands.join (i:=182) (j:=183) (k:=184) (u:=0) (v:=0) r060_004_182 r060_004_183

private theorem partA060W004R160_0_12 : Block grid 60 4 184 186 0 :=
  SexticBands.join (i:=184) (j:=185) (k:=186) (u:=0) (v:=0) r060_004_184 r060_004_185

private theorem partA060W004R160_0_13 : Block grid 60 4 186 188 0 :=
  SexticBands.join (i:=186) (j:=187) (k:=188) (u:=0) (v:=0) r060_004_186 r060_004_187

private theorem partA060W004R160_0_14 : Block grid 60 4 188 190 0 :=
  SexticBands.join (i:=188) (j:=189) (k:=190) (u:=0) (v:=0) r060_004_188 r060_004_189

private theorem partA060W004R160_0_15 : Block grid 60 4 190 192 0 :=
  SexticBands.join (i:=190) (j:=191) (k:=192) (u:=0) (v:=0) r060_004_190 r060_004_191

private theorem partA060W004R160_1_0 : Block grid 60 4 160 164 263 :=
  SexticBands.join (i:=160) (j:=162) (k:=164) (u:=140) (v:=123) partA060W004R160_0_0 partA060W004R160_0_1

private theorem partA060W004R160_1_1 : Block grid 60 4 164 168 185 :=
  SexticBands.join (i:=164) (j:=166) (k:=168) (u:=105) (v:=80) partA060W004R160_0_2 partA060W004R160_0_3

private theorem partA060W004R160_1_2 : Block grid 60 4 168 172 46 :=
  SexticBands.join (i:=168) (j:=170) (k:=172) (u:=46) (v:=0) partA060W004R160_0_4 partA060W004R160_0_5

private theorem partA060W004R160_1_3 : Block grid 60 4 172 176 0 :=
  SexticBands.join (i:=172) (j:=174) (k:=176) (u:=0) (v:=0) partA060W004R160_0_6 partA060W004R160_0_7

private theorem partA060W004R160_1_4 : Block grid 60 4 176 180 0 :=
  SexticBands.join (i:=176) (j:=178) (k:=180) (u:=0) (v:=0) partA060W004R160_0_8 partA060W004R160_0_9

private theorem partA060W004R160_1_5 : Block grid 60 4 180 184 0 :=
  SexticBands.join (i:=180) (j:=182) (k:=184) (u:=0) (v:=0) partA060W004R160_0_10 partA060W004R160_0_11

private theorem partA060W004R160_1_6 : Block grid 60 4 184 188 0 :=
  SexticBands.join (i:=184) (j:=186) (k:=188) (u:=0) (v:=0) partA060W004R160_0_12 partA060W004R160_0_13

private theorem partA060W004R160_1_7 : Block grid 60 4 188 192 0 :=
  SexticBands.join (i:=188) (j:=190) (k:=192) (u:=0) (v:=0) partA060W004R160_0_14 partA060W004R160_0_15

private theorem partA060W004R160_2_0 : Block grid 60 4 160 168 448 :=
  SexticBands.join (i:=160) (j:=164) (k:=168) (u:=263) (v:=185) partA060W004R160_1_0 partA060W004R160_1_1

private theorem partA060W004R160_2_1 : Block grid 60 4 168 176 46 :=
  SexticBands.join (i:=168) (j:=172) (k:=176) (u:=46) (v:=0) partA060W004R160_1_2 partA060W004R160_1_3

private theorem partA060W004R160_2_2 : Block grid 60 4 176 184 0 :=
  SexticBands.join (i:=176) (j:=180) (k:=184) (u:=0) (v:=0) partA060W004R160_1_4 partA060W004R160_1_5

private theorem partA060W004R160_2_3 : Block grid 60 4 184 192 0 :=
  SexticBands.join (i:=184) (j:=188) (k:=192) (u:=0) (v:=0) partA060W004R160_1_6 partA060W004R160_1_7

private theorem partA060W004R160_3_0 : Block grid 60 4 160 176 494 :=
  SexticBands.join (i:=160) (j:=168) (k:=176) (u:=448) (v:=46) partA060W004R160_2_0 partA060W004R160_2_1

private theorem partA060W004R160_3_1 : Block grid 60 4 176 192 0 :=
  SexticBands.join (i:=176) (j:=184) (k:=192) (u:=0) (v:=0) partA060W004R160_2_2 partA060W004R160_2_3

private theorem partA060W004R160_4_0 : Block grid 60 4 160 192 494 :=
  SexticBands.join (i:=160) (j:=176) (k:=192) (u:=494) (v:=0) partA060W004R160_3_0 partA060W004R160_3_1

theorem blockA060W004R160 : Block grid 60 4 160 192 494 := partA060W004R160_4_0

end EHP.Certificates.SexticBands.ThreeQuarters
