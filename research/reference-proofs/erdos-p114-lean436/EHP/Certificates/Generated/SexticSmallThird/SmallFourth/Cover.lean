module

public import EHP.Certificates.Generated.SexticSmallThird.SmallFourth.Group015
public import EHP.Certificates.Generated.SexticSmallThird.SmallFourth.Group016
public import EHP.Certificates.Generated.SexticSmallThird.SmallFourth.Group017
public import EHP.Certificates.Generated.SexticSmallThird.SmallFourth.Group018

@[expose] public section
namespace EHP.Certificates.SexticSmallThird.SmallFourth
open CriticalPair

set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 90000000

theorem box0022 : BoxCovered ⟨⟨-4096,-3584⟩,⟨768,1024⟩⟩ :=
  covered_branch box00220 box00221 box00222 box00223

theorem box0023 : BoxCovered ⟨⟨-3584,-3072⟩,⟨768,1024⟩⟩ :=
  covered_branch box00230 box00231 box00232 box00233

theorem box002 : BoxCovered ⟨⟨-4096,-3072⟩,⟨512,1024⟩⟩ :=
  covered_branch box0020 box0021 box0022 box0023

theorem box00322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨896,1024⟩⟩ :=
  covered_branch box003220 box003221 box003222 box003223

theorem box0032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨768,1024⟩⟩ :=
  covered_branch box00320 box00321 box00322 box00323

theorem box003 : BoxCovered ⟨⟨-3072,-2048⟩,⟨512,1024⟩⟩ :=
  covered_branch box0030 box0031 box0032 box0033

theorem box00 : BoxCovered ⟨⟨-4096,-2048⟩,⟨0,1024⟩⟩ :=
  covered_branch box000 box001 box002 box003

theorem box02003 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020030 box020031 box020032 box020033

theorem box0200 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02000 box02001 box02002 box02003

theorem box02010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1024,1152⟩⟩ :=
  covered_branch box020100 box020101 box020102 box020103

theorem box02011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1024,1152⟩⟩ :=
  covered_branch box020110 box020111 box020112 box020113

theorem box020123 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201230 box0201231 box0201232 box0201233

theorem box02012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020120 box020121 box020122 box020123

theorem box020131 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1152,1216⟩⟩ :=
  covered_branch box0201310 box0201311 box0201312 box0201313

theorem box020132 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201320 box0201321 box0201322 box0201323

theorem box020133 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201330 box0201331 box0201332 box0201333

theorem box02013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020130 box020131 box020132 box020133

theorem box0201 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02010 box02011 box02012 box02013

theorem box020212 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0202120 box0202121 box0202122 box0202123

theorem box020213 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0202130 box0202131 box0202132 box0202133

theorem box02021 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020210 box020211 box020212 box020213

theorem box020230 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0202300 box0202301 box0202302 box0202303

theorem box0202313 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02023130 box02023131 box02023132 box02023133

theorem box020231 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0202310 box0202311 box0202312 box0202313

theorem box0202321 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023210 box02023211 box02023212 box02023213

theorem box0202323 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023230 box02023231 box02023232 box02023233

theorem box020232 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0202320 box0202321 box0202322 box0202323

theorem box0202330 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023300 box02023301 box02023302 box02023303

theorem box0202331 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023310 box02023311 box02023312 box02023313

theorem box0202332 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023320 box02023321 box02023322 box02023323

theorem box0202333 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023330 box02023331 box02023332 box02023333

theorem box020233 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0202330 box0202331 box0202332 box0202333

theorem box02023 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020230 box020231 box020232 box020233

theorem box0202 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02020 box02021 box02022 box02023

theorem box020300 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203000 box0203001 box0203002 box0203003

theorem box020301 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203010 box0203011 box0203012 box0203013

theorem box0203023 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1376,1408⟩⟩ :=
  covered_branch box02030230 box02030231 box02030232 box02030233

theorem box020302 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203020 box0203021 box0203022 box0203023

theorem box0203030 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1344,1376⟩⟩ :=
  covered_branch box02030300 box02030301 box02030302 box02030303

theorem box0203031 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1344,1376⟩⟩ :=
  covered_branch box02030310 box02030311 box02030312 box02030313

theorem box0203032 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1376,1408⟩⟩ :=
  covered_branch box02030320 box02030321 box02030322 box02030323

theorem box020303 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203030 box0203031 box0203032 box0203033

theorem box02030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020300 box020301 box020302 box020303

theorem box020310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203100 box0203101 box0203102 box0203103

theorem box020311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203110 box0203111 box0203112 box0203113

theorem box020312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203120 box0203121 box0203122 box0203123

theorem box02031 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020310 box020311 box020312 box020313

theorem box0203200 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032000 box02032001 box02032002 box02032003

theorem box0203201 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032010 box02032011 box02032012 box02032013

theorem box0203202 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02032020 box02032021 box02032022 box02032023

theorem box0203203 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02032030 box02032031 box02032032 box02032033

theorem box020320 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203200 box0203201 box0203202 box0203203

theorem box0203210 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032100 box02032101 box02032102 box02032103

theorem box020321 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203210 box0203211 box0203212 box0203213

theorem box0203220 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02032200 box02032201 box02032202 box02032203

theorem box020322 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0203220 box0203221 box0203222 box0203223

theorem box020323 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0203230 box0203231 box0203232 box0203233

theorem box02032 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020320 box020321 box020322 box020323

theorem box020330 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203300 box0203301 box0203302 box0203303

theorem box02033 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020330 box020331 box020332 box020333

theorem box0203 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02030 box02031 box02032 box02033

theorem box020 : BoxCovered ⟨⟨-4096,-3072⟩,⟨1024,1536⟩⟩ :=
  covered_branch box0200 box0201 box0202 box0203

theorem box02100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1024,1152⟩⟩ :=
  covered_branch box021000 box021001 box021002 box021003

theorem box02102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1152,1280⟩⟩ :=
  covered_branch box021020 box021021 box021022 box021023

theorem box0210 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02100 box02101 box02102 box02103

theorem box02120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1280,1408⟩⟩ :=
  covered_branch box021200 box021201 box021202 box021203

theorem box02122 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1408,1536⟩⟩ :=
  covered_branch box021220 box021221 box021222 box021223

theorem box0212 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02120 box02121 box02122 box02123

theorem box021 : BoxCovered ⟨⟨-3072,-2048⟩,⟨1024,1536⟩⟩ :=
  covered_branch box0210 box0211 box0212 box0213

theorem box0220101 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1536,1568⟩⟩ :=
  covered_branch box02201010 box02201011 box02201012 box02201013

theorem box0220103 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1568,1600⟩⟩ :=
  covered_branch box02201030 box02201031 box02201032 box02201033

theorem box022010 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0220100 box0220101 box0220102 box0220103

theorem box0220110 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1536,1568⟩⟩ :=
  covered_branch box02201100 box02201101 box02201102 box02201103

theorem box0220112 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1568,1600⟩⟩ :=
  covered_branch box02201120 box02201121 box02201122 box02201123

theorem box022011 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0220110 box0220111 box0220112 box0220113

theorem box0220121 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1600,1632⟩⟩ :=
  covered_branch box02201210 box02201211 box02201212 box02201213

theorem box022012 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0220120 box0220121 box0220122 box0220123

theorem box022013 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0220130 box0220131 box0220132 box0220133

theorem box02201 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022010 box022011 box022012 box022013

theorem box022031 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1664,1728⟩⟩ :=
  covered_branch box0220310 box0220311 box0220312 box0220313

theorem box022033 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1728,1792⟩⟩ :=
  covered_branch box0220330 box0220331 box0220332 box0220333

theorem box02203 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022030 box022031 box022032 box022033

theorem box0220 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02200 box02201 box02202 box02203

theorem box022100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0221000 box0221001 box0221002 box0221003

theorem box022101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0221010 box0221011 box0221012 box0221013

theorem box022102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0221020 box0221021 box0221022 box0221023

theorem box02210 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022100 box022101 box022102 box022103

theorem box02211 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022110 box022111 box022112 box022113

theorem box02212 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022120 box022121 box022122 box022123

theorem box02213 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022130 box022131 box022132 box022133

theorem box0221 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02210 box02211 box02212 box02213

theorem box0222 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02220 box02221 box02222 box02223

theorem box02230 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1792,1920⟩⟩ :=
  covered_branch box022300 box022301 box022302 box022303

theorem box02231 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1792,1920⟩⟩ :=
  covered_branch box022310 box022311 box022312 box022313

theorem box02232 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1920,2048⟩⟩ :=
  covered_branch box022320 box022321 box022322 box022323

theorem box0223 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02230 box02231 box02232 box02233

theorem box022 : BoxCovered ⟨⟨-4096,-3072⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0220 box0221 box0222 box0223

theorem box0230 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02300 box02301 box02302 box02303

theorem box0231 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02310 box02311 box02312 box02313

theorem box0232 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02320 box02321 box02322 box02323

theorem box0233 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02330 box02331 box02332 box02333

theorem box023 : BoxCovered ⟨⟨-3072,-2048⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0230 box0231 box0232 box0233

theorem box02 : BoxCovered ⟨⟨-4096,-2048⟩,⟨1024,2048⟩⟩ :=
  covered_branch box020 box021 box022 box023

theorem box032 : BoxCovered ⟨⟨-2048,-1024⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0320 box0321 box0322 box0323

theorem box03 : BoxCovered ⟨⟨-2048,0⟩,⟨1024,2048⟩⟩ :=
  covered_branch box030 box031 box032 box033

theorem box0 : BoxCovered ⟨⟨-4096,0⟩,⟨0,2048⟩⟩ :=
  covered_branch box00 box01 box02 box03

theorem box13 : BoxCovered ⟨⟨2048,4096⟩,⟨1024,2048⟩⟩ :=
  covered_branch box130 box131 box132 box133

theorem box1 : BoxCovered ⟨⟨0,4096⟩,⟨0,2048⟩⟩ :=
  covered_branch box10 box11 box12 box13

theorem box20010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2048,2176⟩⟩ :=
  covered_branch box200100 box200101 box200102 box200103

theorem box2001 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20010 box20011 box20012 box20013

theorem box2003 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20030 box20031 box20032 box20033

theorem box200 : BoxCovered ⟨⟨-4096,-3072⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2000 box2001 box2002 box2003

theorem box2010 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20100 box20101 box20102 box20103

theorem box2011 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20110 box20111 box20112 box20113

theorem box2012 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20120 box20121 box20122 box20123

theorem box2013 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20130 box20131 box20132 box20133

theorem box201 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2010 box2011 box2012 box2013

theorem box2030 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20300 box20301 box20302 box20303

theorem box2031 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20310 box20311 box20312 box20313

theorem box2032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20320 box20321 box20322 box20323

theorem box2033 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20330 box20331 box20332 box20333

theorem box203 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2030 box2031 box2032 box2033

theorem box20 : BoxCovered ⟨⟨-4096,-2048⟩,⟨2048,3072⟩⟩ :=
  covered_branch box200 box201 box202 box203

theorem box210 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2100 box2101 box2102 box2103

theorem box211 : BoxCovered ⟨⟨-1024,0⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2110 box2111 box2112 box2113

theorem box212 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2120 box2121 box2122 box2123

theorem box213 : BoxCovered ⟨⟨-1024,0⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2130 box2131 box2132 box2133

theorem box21 : BoxCovered ⟨⟨-2048,0⟩,⟨2048,3072⟩⟩ :=
  covered_branch box210 box211 box212 box213

theorem box2211 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3072,3328⟩⟩ :=
  covered_branch box22110 box22111 box22112 box22113

theorem box221 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2210 box2211 box2212 box2213

theorem box22 : BoxCovered ⟨⟨-4096,-2048⟩,⟨3072,4096⟩⟩ :=
  covered_branch box220 box221 box222 box223

theorem box2302 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23020 box23021 box23022 box23023

theorem box230 : BoxCovered ⟨⟨-2048,-1024⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2300 box2301 box2302 box2303

theorem box2312 : BoxCovered ⟨⟨-1024,-512⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23120 box23121 box23122 box23123

theorem box231 : BoxCovered ⟨⟨-1024,0⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2310 box2311 box2312 box2313

theorem box2320 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23200 box23201 box23202 box23203

theorem box2321 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23210 box23211 box23212 box23213

theorem box232 : BoxCovered ⟨⟨-2048,-1024⟩,⟨3584,4096⟩⟩ :=
  covered_branch box2320 box2321 box2322 box2323

theorem box2330 : BoxCovered ⟨⟨-1024,-512⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23300 box23301 box23302 box23303

theorem box2332 : BoxCovered ⟨⟨-1024,-512⟩,⟨3840,4096⟩⟩ :=
  covered_branch box23320 box23321 box23322 box23323

theorem box233 : BoxCovered ⟨⟨-1024,0⟩,⟨3584,4096⟩⟩ :=
  covered_branch box2330 box2331 box2332 box2333

theorem box23 : BoxCovered ⟨⟨-2048,0⟩,⟨3072,4096⟩⟩ :=
  covered_branch box230 box231 box232 box233

theorem box2 : BoxCovered ⟨⟨-4096,0⟩,⟨2048,4096⟩⟩ :=
  covered_branch box20 box21 box22 box23

theorem box302 : BoxCovered ⟨⟨0,1024⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3020 box3021 box3022 box3023

theorem box303 : BoxCovered ⟨⟨1024,2048⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3030 box3031 box3032 box3033

theorem box30 : BoxCovered ⟨⟨0,2048⟩,⟨2048,3072⟩⟩ :=
  covered_branch box300 box301 box302 box303

theorem box31 : BoxCovered ⟨⟨2048,4096⟩,⟨2048,3072⟩⟩ :=
  covered_branch box310 box311 box312 box313

theorem box320 : BoxCovered ⟨⟨0,1024⟩,⟨3072,3584⟩⟩ :=
  covered_branch box3200 box3201 box3202 box3203

theorem box321 : BoxCovered ⟨⟨1024,2048⟩,⟨3072,3584⟩⟩ :=
  covered_branch box3210 box3211 box3212 box3213

theorem box3223 : BoxCovered ⟨⟨512,1024⟩,⟨3840,4096⟩⟩ :=
  covered_branch box32230 box32231 box32232 box32233

theorem box322 : BoxCovered ⟨⟨0,1024⟩,⟨3584,4096⟩⟩ :=
  covered_branch box3220 box3221 box3222 box3223

theorem box323 : BoxCovered ⟨⟨1024,2048⟩,⟨3584,4096⟩⟩ :=
  covered_branch box3230 box3231 box3232 box3233

theorem box32 : BoxCovered ⟨⟨0,2048⟩,⟨3072,4096⟩⟩ :=
  covered_branch box320 box321 box322 box323

theorem box3 : BoxCovered ⟨⟨0,4096⟩,⟨2048,4096⟩⟩ :=
  covered_branch box30 box31 box32 box33

theorem boxRoot : BoxCovered ⟨⟨-4096,4096⟩,⟨0,4096⟩⟩ :=
  covered_branch box0 box1 box2 box3

theorem disk : Covered 6 caps Limit root := boxRoot

end EHP.Certificates.SexticSmallThird.SmallFourth
