import Cowsay.CowFile

/-!
The 47 classic cowsay art templates, embedded as Lean string data.
Original art and attribution comments are from Tony Monroe's cowsay distribution:
https://github.com/tnalpgge/rank-amateur-cowsay
Distributed under GPL-3.0; see LICENSE and NOTICE in the project root.
No original Perl code is executed or required.
-/
namespace Cowsay

private def builtinArt : List (String × String) := [
  -- ##
  -- ## Beavis, with Zen philosophy removed.
  -- ##
  ("beavis.zen", "   $thoughts         __------~~-,\n    $thoughts      ,'            ,\n          /               \\\\\n         /                :\n        |                  '\n        |                  |\n        |                  |\n         |   _--           |\n         _| =-.     .-.   ||\n         o|/o/       _.   |\n         /  ~          \\\\ |\n       (____\\@)  ___~    |\n          |_===~~~.`    |\n       _______.--~     |\n       \\\\________       |\n                \\\\      |\n              __/-___-- -__\n             /            _ \\\\\n"),
  -- ##
  -- ## Blowfish
  -- ##
  ("blowfish", "   $thoughts\n    $thoughts\n               |    .\n           .   |L  /|\n       _ . |\\\\ _| \\\\--+._/| .\n      / ||\\\\| Y J  )   / |/| ./\n     J  |)'( |        ` F`.'/\n   -<|  F         __     .-<\n     | /       .-'. `.  /-. L___\n     J \\\\      <    \\\\  | | O\\\\|.-'\n   _J \\\\  .-    \\\\/ O | | \\\\  |F\n  '-F  -<_.     \\\\   .-'  `-' L__\n __J  _   _.     >-'  )._.   |-'\n `-|.'   /_.           \\\\_|   F\n   /.-   .                _.<\n  /'    /.'             .'  `\\\\\n   /L  /'   |/      _.-'-\\\\\n  /'J       ___.---'\\\\|\n    |\\\\  .--' V  | `. `\n    |/`. `-.     `._)\n       / .-.\\\\\n VK    \\\\ (  `\\\\\n        `.\\\\\n\n"),
  -- ##
  -- ## A cow with a bong, from lars@csua.berkeley.edu
  -- ##
  ("bong", "         $thoughts\n          $thoughts\n            ^__^ \n    _______/($eyes)\n/\\\\/(       /(__)\n   | W----|| |~|\n   ||     || |~|  ~~\n             |~|  ~\n             |_| o\n             |#|/\n            _+#+_\n"),
  -- ##
  -- ## The Budweiser frogs
  -- ##
  ("bud-frogs", "     $thoughts\n      $thoughts\n          oO)-.                       .-(Oo\n         /__  _\\\\                     /_  __\\\\\n         \\\\  \\\\(  |     ()~()         |  )/  /\n          \\\\__|\\\\ |    (-___-)        | /|__/\n          '  '--'    ==`-'==        '--'  '\n"),
  -- ##
  -- ## A cute little wabbit
  -- ##
  ("bunny", "  $thoughts\n   $thoughts   \\\\\n        \\\\ /\\\\\n        ( )\n      .( o ).\n"),
  -- ##
  -- ## The cheese from milk & cheese
  -- ##
  ("cheese", "   $thoughts\n    $thoughts\n      _____   _________\n     /     \\\\_/         |\n    |                 ||\n    |                 ||\n   |    ###\\\\  /###   | |\n   |     0  \\\\/  0    | |\n  /|                 | |\n / |        <        |\\\\ \\\\\n| /|                 | | |\n| |     \\\\_______/   |  | |\n| |                 | / /\n/||                 /|||\n   ----------------|\n        | |    | |\n        ***    ***\n       /___\\\\  /___\\\\\n"),
  -- ##
  -- ## A cowering cow
  -- ##
  ("cower", "     $thoughts\n      $thoughts\n        ,__, |    | \n        (oo)\\\\|    |___\n        (__)\\\\|    |   )\\\\_\n             |    |_w |  \\\\\n             |    |  ||   *\n\n             Cower....\n"),
  -- ##
  -- ## 4.4 >> 5.4
  -- ##
  ("daemon", "   $thoughts         ,        ,\n    $thoughts       /(        )`\n     $thoughts      \\\\ \\\\___   / |\n            /- _  `-/  '\n           (/\\\\/ \\\\ \\\\   /\\\\\n           / /   | `    \\\\\n           O O   ) /    |\n           `-^--'`<     '\n          (_.)  _  )   /\n           `.___/`    /\n             `-----' /\n<----.     __ / __   \\\\\n<----|====O)))==) \\\\) /====\n<----'    `--' `.__,' \\\\\n             |        |\n              \\\\       /\n        ______( (_  / \\\\______\n      ,'  ,-----'   |        \\\\\n      `--{__________)        \\\\/\n"),
  ("default", "        $thoughts   ^__^\n         $thoughts  ($eyes)\\\\_______\n            (__)\\\\       )\\\\/\\\\\n             $tongue ||----w |\n                ||     ||\n"),
  -- ##
  -- ## A dragon smiting a cow, possible credit to kube@csua.berkeley.edu
  -- ##
  ("dragon-and-cow", "                       $thoughts                    ^    /^\n                        $thoughts                  / \\\\  // \\\\\n                         $thoughts   |\\\\___/|      /   \\\\//  .\\\\\n                          $thoughts  /O  O  \\\\__  /    //  | \\\\ \\\\           *----*\n                            /     /  \\\\/_/    //   |  \\\\  \\\\          \\\\   |\n                            \\@___\\@`    \\\\/_   //    |   \\\\   \\\\         \\\\/\\\\ \\\\\n                           0/0/|       \\\\/_ //     |    \\\\    \\\\         \\\\  \\\\\n                       0/0/0/0/|        \\\\///      |     \\\\     \\\\       |  |\n                    0/0/0/0/0/_|_ /   (  //       |      \\\\     _\\\\     |  /\n                 0/0/0/0/0/0/`/,_ _ _/  ) ; -.    |    _ _\\\\.-~       /   /\n                             ,-}        _      *-.|.-~-.           .~    ~\n            \\\\     \\\\__/        `/\\\\      /                 ~-. _ .-~      /\n             \\\\____($eyes)           *.   }            {                   /\n             (    (--)          .----~-.\\\\        \\\\-`                 .~\n             //__\\\\\\\\  \\\\__ Ack!   ///.----..<        \\\\             _ -~\n            //    \\\\\\\\               ///-._ _ _ _ _ _ _{^ - - - - ~\n"),
  -- ##
  -- ## The Whitespace Dragon
  -- ##
  ("dragon", "      $thoughts                    / \\\\  //\\\\\n       $thoughts    |\\\\___/|      /   \\\\//  \\\\\\\\\n            /0  0  \\\\__  /    //  | \\\\ \\\\    \n           /     /  \\\\/_/    //   |  \\\\  \\\\  \n           \\@_^_\\@'/   \\\\/_   //    |   \\\\   \\\\ \n           //_^_/     \\\\/_ //     |    \\\\    \\\\\n        ( //) |        \\\\///      |     \\\\     \\\\\n      ( / /) _|_ /   )  //       |      \\\\     _\\\\\n    ( // /) '/,_ _ _/  ( ; -.    |    _ _\\\\.-~        .-~~~^-.\n  (( / / )) ,-{        _      `-.|.-~-.           .~         `.\n (( // / ))  '/\\\\      /                 ~-. _ .-~      .-~^-.  \\\\\n (( /// ))      `.   {            }                   /      \\\\  \\\\\n  (( / ))     .----~-.\\\\        \\\\-'                 .~         \\\\  `. \\\\^-.\n             ///.----..>        \\\\             _ -~             `.  ^-`  ^-_\n               ///-._ _ _ _ _ _ _}^ - - - - ~                     ~-- ,.-~\n                                                                  /.-~\n"),
  -- ##
  -- ## Do we need to explain this?
  -- ##
  ("elephant-in-snake", "   $thoughts\n    $thoughts              ....       \n           ........    .      \n          .            .      \n         .             .      \n.........              .......\n..............................\n\nElephant inside ASCII snake\n"),
  -- ##
  -- ## An elephant out and about
  -- ##
  ("elephant", " $thoughts     /\\\\  ___  /\\\\\n  $thoughts   // \\\\/   \\\\/ \\\\\\\\\n     ((    O O    ))\n      \\\\\\\\ /     \\\\ //\n       \\\\/  | |  \\\\/ \n        |  | |  |  \n        |  | |  |  \n        |   o   |  \n        | |   | |  \n        |m|   |m|  \n"),
  -- ##
  -- ## Evil-looking eyes
  -- ##
  ("eyes", "    $thoughts\n     $thoughts\n                                   .::!!!!!!!:.\n  .!!!!!:.                        .:!!!!!!!!!!!!\n  ~~~~!!!!!!.                 .:!!!!!!!!!UWWW\\$\\$\\$ \n      :\\$\\$NWX!!:           .:!!!!!!XUWW\\$\\$\\$\\$\\$\\$\\$\\$\\$P \n      \\$\\$\\$\\$\\$##WX!:      .<!!!!UW\\$\\$\\$\\$\"  \\$\\$\\$\\$\\$\\$\\$\\$# \n      \\$\\$\\$\\$\\$  \\$\\$\\$UX   :!!UW\\$\\$\\$\\$\\$\\$\\$\\$\\$   4\\$\\$\\$\\$\\$* \n      ^\\$\\$\\$B  \\$\\$\\$\\$\\\\     \\$\\$\\$\\$\\$\\$\\$\\$\\$\\$\\$\\$   d\\$\\$R\" \n        \"*\\$bd\\$\\$\\$\\$      '*\\$\\$\\$\\$\\$\\$\\$\\$\\$\\$\\$o+#\" \n             \"\"\"\"          \"\"\"\"\"\"\" \n"),
  -- ##
  -- ## The flaming sheep, contributed by Geordan Rosario (geordan@csua.berkeley.edu)
  -- ##
  ("flaming-sheep", "  $thoughts            .    .     .   \n   $thoughts      .  . .     `  ,     \n    $thoughts    .; .  : .' :  :  : . \n     $thoughts   i..`: i` i.i.,i  i . \n      $thoughts   `,--.|i |i|ii|ii|i: \n           U${eyes}U\\\\.'\\@\\@\\@\\@\\@\\@`.||' \n           \\\\__/(\\@\\@\\@\\@\\@\\@\\@\\@\\@\\@)'  \n                (\\@\\@\\@\\@\\@\\@\\@\\@)    \n                `YY~~~~YY'    \n                 ||    ||     \n"),
  -- ##
  -- ## Ghostbusters!
  -- ##
  ("ghostbusters", "          $thoughts\n           $thoughts\n            $thoughts          __---__\n                    _-       /--______\n               __--( /     \\\\ )XXXXXXXXXXX\\\\v.\n             .-XXX(   O   O  )XXXXXXXXXXXXXXX-\n            /XXX(       U     )        XXXXXXX\\\\\n          /XXXXX(              )--_  XXXXXXXXXXX\\\\\n         /XXXXX/ (      O     )   XXXXXX   \\\\XXXXX\\\\\n         XXXXX/   /            XXXXXX   \\\\__ \\\\XXXXX\n         XXXXXX__/          XXXXXX         \\\\__---->\n ---___  XXX__/          XXXXXX      \\\\__         /\n   \\\\-  --__/   ___/\\\\  XXXXXX            /  ___--/=\n    \\\\-\\\\    ___/    XXXXXX              '--- XXXXXX\n       \\\\-\\\\/XXX\\\\ XXXXXX                      /XXXXX\n         \\\\XXXXXXXXX   \\\\                    /XXXXX/\n          \\\\XXXXXX      >                 _/XXXXX/\n            \\\\XXXXX--__/              __-- XXXX/\n             -XXXXXXXX---------------  XXXXXX-\n                \\\\XXXXXXXXXXXXXXXXXXXXXXXXXX/\n                  \"\"VXXXXXXXXXXXXXXXXXXV\"\"\n"),
  -- ##
  -- ## Go stick yer head in a cow.
  -- ##
  ("head-in", "    $thoughts\n     $thoughts\n    ^__^         /\n    ($eyes)\\\\_______/  _________\n    (__)\\\\       )=(  ____|_ \\\\_____\n   $tongue   ||----w |  \\\\ \\\\     \\\\_____ |\n        ||     ||   ||           ||\n"),
  -- ##
  -- ## Hello Kitty
  -- ##
  ("hellokitty", "  $thoughts\n   $thoughts\n      /\\\\_)o<\n     |      \\\\\n     | O . O|\n      \\\\_____/\n"),
  -- ##
  -- ## A lovers' empbrace
  -- ##
  ("kiss", "     $thoughts\n      $thoughts\n             ,;;;;;;;,\n            ;;;;;;;;;;;,\n           ;;;;;'_____;'\n           ;;;(/))))|((\\\\\n           _;;((((((|))))\n          / |_\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\n     .--~(  \\\\ ~))))))))))))\n    /     \\\\  `\\\\-(((((((((((\\\\\\\\\n    |    | `\\\\   ) |\\\\       /|)\n     |    |  `. _/  \\\\_____/ |\n      |    , `\\\\~            /\n       |    \\\\  \\\\           /\n      | `.   `\\\\|          /\n      |   ~-   `\\\\        /\n       \\\\____~._/~ -_,   (\\\\\n        |-----|\\\\   \\\\    ';;\n       |      | :;;;'     \\\\\n      |  /    |            |\n      |       |            |\n"),
  -- ##
  -- ## A kitten of sorts, I think
  -- ##
  ("kitty", "     $thoughts\n      $thoughts\n       (\"`-'  '-/\") .___..--' ' \"`-._\n         ` *_ *  )    `-.   (      ) .`-.__. `)\n         (_Y_.) ' ._   )   `._` ;  `` -. .-'\n      _.. `--'_..-_/   /--' _ .' ,4\n   ( i l ),-''  ( l i),'  ( ( ! .-'    \n"),
  -- ##
  -- ## From the canonical koala collection
  -- ##
  ("koala", "  $thoughts\n   $thoughts\n       ___  \n     {~._.~}\n      ( Y )\n     ()~*~()   \n     (_)-(_)   \n"),
  -- ##
  -- ## It's a Kosh Cow!
  -- ##
  ("kosh", "    $thoughts\n     $thoughts\n      $thoughts\n  ___       _____     ___\n /   \\\\     /    /|   /   \\\\\n|     |   /    / |  |     |\n|     |  /____/  |  |     |     \n|     |  |    |  |  |     |\n|     |  | {} | /   |     |\n|     |  |____|/    |     |\n|     |    |==|     |     |\n|      \\\\___________/      |\n|                         |\n|                         |\n"),
  -- ##
  -- ## From the canonical koala collection
  -- ##
  ("luke-koala", "  $thoughts\n   $thoughts          .\n       ___   //\n     {~._.~}// \n      ( Y )K/  \n     ()~*~()   \n     (_)-(_)   \n     Luke    \n     Sywalker\n     koala   \n"),
  -- ##
  -- ## A meowing tiger?
  -- ##
  ("meow", "  $thoughts\n   $thoughts ,   _ ___.--'''`--''//-,-_--_.\n      \\\\`\"' ` || \\\\\\\\ \\\\ \\\\\\\\/ / // / ,-\\\\\\\\`,_\n     /'`  \\\\ \\\\ || Y  | \\\\|/ / // / - |__ `-,\n    /\\@\"\\\\  ` \\\\ `\\\\ |  | ||/ // | \\\\/  \\\\  `-._`-,_.,\n   /  _.-. `.-\\\\,___/\\\\ _/|_/_\\\\_\\\\/|_/ |     `-._._)\n   `-'``/  /  |  // \\\\__/\\\\__  /  \\\\__/ \\\\\n        `-'  /-\\\\/  | -|   \\\\__ \\\\   |-' |\n          __/\\\\ / _/ \\\\/ __,-'   ) ,' _|'\n         (((__/(((_.' ((___..-'((__,'\n"),
  -- ##
  -- ## Milk from Milk and Cheese
  -- ##
  ("milk", " $thoughts     ____________ \n  $thoughts    |__________|\n      /           /\\\\\n     /           /  \\\\\n    /___________/___/|\n    |          |     |\n    |  ==\\\\ /== |     |\n    |   O   O  | \\\\ \\\\ |\n    |     <    |  \\\\ \\\\|\n   /|          |   \\\\ \\\\\n  / |  \\\\_____/ |   / /\n / /|          |  / /|\n/||\\\\|          | /||\\\\/\n    -------------|   \n        | |    | | \n       <__/    \\\\__>\n"),
  -- ##
  -- ## MOOfasa.
  -- ##
  ("moofasa", "       $thoughts    ____\n        $thoughts  /    \\\\\n          | ^__^ |\n          | ($eyes) |______\n          | (__) |      )\\\\/\\\\\n           \\\\____/|----w |\n                ||     ||\n\n\t         Moofasa\n"),
  ("moose", "  $thoughts\n   $thoughts   \\\\_\\\\_    _/_/\n    $thoughts      \\\\__/\n           ($eyes)\\\\_______\n           (__)\\\\       )\\\\/\\\\\n            $tongue ||----w |\n               ||     ||\n"),
  -- ##
  -- ## A mutilated cow, from aspolito@csua.berkeley.edu
  -- ##
  ("mutilated", "       $thoughts   \\\\_______\n v__v   $thoughts  \\\\   O   )\n ($eyes)      ||----w |\n (__)      ||     ||  \\\\/\\\\\n  $tongue\n"),
  -- ##
  -- ## Ren 
  -- ##
  ("ren", "   $thoughts\n    $thoughts\n    ____  \n   /# /_\\\\_\n  |  |/o\\\\o\\\\\n  |  \\\\\\\\_/_/\n / |_   |  \n|  ||\\\\_ ~| \n|  ||| \\\\/  \n|  |||_    \n \\\\//  |    \n  ||  |    \n  ||_  \\\\   \n  \\\\_|  o|  \n  /\\\\___/   \n /  ||||__ \n    (___)_)\n"),
  -- ##
  -- ## Satanic cow, source unknown.
  -- ##
  ("satanic", "     $thoughts\n      $thoughts  (__)  \n         (\\\\/)  \n  /-------\\\\/    \n / | 666 ||    \n*  ||----||      \n   ~~    ~~      \n"),
  -- ##
  -- ## The non-flaming sheep.
  -- ##
  ("sheep", "  $thoughts\n   $thoughts\n       __     \n      U${eyes}U\\\\.'\\@\\@\\@\\@\\@\\@`.\n      \\\\__/(\\@\\@\\@\\@\\@\\@\\@\\@\\@\\@)\n           (\\@\\@\\@\\@\\@\\@\\@\\@)\n           `YY~~~~YY'\n            ||    ||\n"),
  -- ##
  -- ## This 'Scowleton' brought to you by one of 
  -- ## {appel,kube,rowe}@csua.berkeley.edu
  -- ##
  ("skeleton", "          $thoughts      (__)      \n           $thoughts     /$eyes|  \n            $thoughts   (_\"_)*+++++++++*\n                   //I#\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\\I\\\\\n                   I[I|I|||||I I `\n                   I`I'///'' I I\n                   I I       I I\n                   ~ ~       ~ ~\n                     Scowleton\n"),
  -- ##
  -- ## A small cow, artist unknown
  -- ##
  ("small", "       $thoughts   ,__,\n        $thoughts  ($eyes)____\n           (__)    )\\\\\n            $tongue||--|| *\n"),
  -- ##
  -- ## A cow performing an unnatural act, artist unknown.
  -- ##
  ("sodomized", "      $thoughts                _\n       $thoughts              (_)\n        $thoughts   ^__^       / \\\\\n         $thoughts  ($eyes)\\\\_____/_\\\\ \\\\\n            (__)\\\\       ) /\n             $tongue ||----w ((\n                ||     ||>> \n"),
  -- ##
  -- ## A stegosaur with a top hat?
  -- ##
  ("stegosaurus", "$thoughts                             .       .\n $thoughts                           / `.   .' \" \n  $thoughts                  .---.  <    > <    >  .---.\n   $thoughts                 |    \\\\  \\\\ - ~ ~ - /  /    |\n         _____          ..-~             ~-..-~\n        |     |   \\\\~~~\\\\.'                    `./~~~/\n       ---------   \\\\__/                        \\\\__/\n      .'  O    \\\\     /               /       \\\\  \" \n     (_____,    `._.'               |         }  \\\\/~~~/\n      `----.          /       }     |        /    \\\\__/\n            `-.      |       /      |       /      `. ,~~|\n                ~-.__|      /_ - ~ ^|      /- _      `..-'   \n                     |     /        |     /     ~-.     `-. _  _  _\n                     |_____|        |_____|         ~ - . _ _ _ _ _>\n"),
  -- ##
  -- ## Stimpy!
  -- ##
  ("stimpy", "  $thoughts     .    _  .    \n   $thoughts    |\\\\_|/__/|    \n       / / \\\\/ \\\\  \\\\  \n      /__|O||O|__ \\\\ \n     |/_ \\\\_/\\\\_/ _\\\\ |  \n     | | (____) | ||  \n     \\\\/\\\\___/\\\\__/  // \n     (_/         ||\n      |          ||\n      |          ||\\\\   \n       \\\\        //_/  \n        \\\\______//\n       __ || __||\n      (____(____)\n"),
  -- ##
  -- ## A cow being milked, probably from Lars Smith (lars@csua.berkeley.edu)
  -- ##
  ("supermilker", "  $thoughts   ^__^\n   $thoughts  ($eyes)\\\\_______        ________\n      (__)\\\\       )\\\\/\\\\    |Super |\n       $tongue ||----W |       |Milker|\n          ||    UDDDDDDDDD|______|\n"),
  -- ##
  -- ## A cow operation, artist unknown
  -- ##
  ("surgery", "          $thoughts           \\\\  / \n           $thoughts           \\\\/  \n               (__)    /\\\\         \n               ($eyes)   O  O        \n               _\\\\/_   //         \n         *    (    ) //       \n          \\\\  (\\\\\\\\    //       \n           \\\\(  \\\\\\\\    )                              \n            (   \\\\\\\\   )   /\\\\                          \n  ___[\\\\______/^^^^^^^\\\\__/) o-)__                     \n |\\\\__[=======______//________)__\\\\                    \n \\\\|_______________//____________|                    \n     |||      || //||     |||\n     |||      || @.||     |||                        \n      ||      \\\\/  .\\\\/      ||                        \n                 . .                                 \n                '.'.`                                \n\n            COW-OPERATION                           \n"),
  -- ##
  -- ## A cow performing an unnatural act, artist unknown.
  -- ##
  ("telebears", "      $thoughts                _\n       $thoughts              (_)   <-- TeleBEARS\n        $thoughts   ^__^       / \\\\\n         $thoughts  ($eyes)\\\\_____/_\\\\ \\\\\n            (__)\\\\  you  ) /\n             $tongue ||----w ((\n                ||     ||>> \n"),
  -- ##
  -- ## A cow with three eyes, brought to you by dpetrou@csua.berkeley.edu
  -- ##
  ("three-eyes", "        $thoughts  ^___^\n         $thoughts ($eyes)\\\\_______\n           (___)\\\\       )\\\\/\\\\\n            $tongue  ||----w |\n                ||     ||\n"),
  -- ##
  -- ## Turkey!
  -- ##
  ("turkey", "  $thoughts                                  ,+*^^*+___+++_\n   $thoughts                           ,*^^^^              )\n    $thoughts                       _+*                     ^**+_\n     $thoughts                    +^       _ _++*+_+++_,         )\n              _+^^*+_    (     ,+*^ ^          \\\\+_        )\n             {       )  (    ,(    ,_+--+--,      ^)      ^\\\\\n            { (\\@)    } f   ,(  ,+-^ __*_*_  ^^\\\\_   ^\\\\       )\n           {:;-/    (_+*-+^^^^^+*+*<_ _++_)_    )    )      /\n          ( /  (    (        ,___    ^*+_+* )   <    <      \\\\\n           U _/     )    *--<  ) ^\\\\-----++__)   )    )       )\n            (      )  _(^)^^))  )  )\\\\^^^^^))^*+/    /       /\n          (      /  (_))_^)) )  )  ))^^^^^))^^^)__/     +^^\n         (     ,/    (^))^))  )  ) ))^^^^^^^))^^)       _)\n          *+__+*       (_))^)  ) ) ))^^^^^^))^^^^^)____*^\n          \\\\             \\\\_)^)_)) ))^^^^^^^^^^))^^^^)\n           (_             ^\\\\__^^^^^^^^^^^^))^^^^^^^)\n             ^\\\\___            ^\\\\__^^^^^^))^^^^^^^^)\\\\\\\\\n                  ^^^^^\\\\uuu/^^\\\\uuu/^^^^\\\\^\\\\^\\\\^\\\\^\\\\^\\\\^\\\\^\\\\\n                     ___) >____) >___   ^\\\\_\\\\_\\\\_\\\\_\\\\_\\\\_\\\\)\n                    ^^^//\\\\\\\\_^^//\\\\\\\\_^       ^(\\\\_\\\\_\\\\_\\\\)\n                      ^^^ ^^ ^^^ ^\n"),
  -- ##
  -- ## A mysterious turtle...
  -- ##
  ("turtle", "    $thoughts                                  ___-------___\n     $thoughts                             _-~~             ~~-_\n      $thoughts                         _-~                    /~-_\n             /^\\\\__/^\\\\         /~  \\\\                   /    \\\\\n           /|  O|| O|        /      \\\\_______________/        \\\\\n          | |___||__|      /       /                \\\\          \\\\\n          |          \\\\    /      /                    \\\\          \\\\\n          |   (_______) /______/                        \\\\_________ \\\\\n          |         / /         \\\\                      /            \\\\\n           \\\\         \\\\^\\\\\\\\         \\\\                  /               \\\\     /\n             \\\\         ||           \\\\______________/      _-_       //\\\\__//\n               \\\\       ||------_-~~-_ ------------- \\\\ --/~   ~\\\\    || __/\n                 ~-----||====/~     |==================|       |/~~~~~\n                  (_(__/  ./     /                    \\\\_\\\\      \\\\.\n                         (_(___/                         \\\\_____)_)\n"),
  -- ##
  -- ## TuX
  -- ## (c) pborys@p-soft.silesia.linux.org.pl 
  -- ##
  ("tux", "   $thoughts\n    $thoughts\n        .--.\n       |o_o |\n       |:_/ |\n      //   \\\\ \\\\\n     (|     | )\n    /'\\\\_   _/`\\\\\n    \\\\___)=(___/\n\n"),
  -- ##
  -- ## The cow from a file called cow-n-horn, artist unknown.
  -- ##
  ("udder", "  $thoughts\n   $thoughts    (__)               \n        $eyes\\\\               \n       ('') \\\\---------     \n        $tongue\\\\           \\\\    \n           |          |\\\\   \n           ||---(  )_|| *  \n           ||    UU  ||    \n           ==        ==    \n"),
  -- ##
  -- ## Another canonical koala?
  -- ##
  ("vader-koala", "   $thoughts\n    $thoughts        .\n     .---.  //\n    Y|o o|Y// \n   /_(i=i)K/ \n   ~()~*~()~  \n    (_)-(_)   \n\n     Darth \n     Vader    \n     koala        \n"),
  -- ##
  -- ## Cowth Vader, from geordan@csua.berkeley.edu
  -- ##
  ("vader", "        $thoughts    ,-^-.\n         $thoughts   !oYo!\n          $thoughts /./=\\\\.\\\\______\n               ##        )\\\\/\\\\\n                ||-----w||\n                ||      ||\n\n               Cowth Vader\n"),
  -- ##
  -- ## A cow wadvertising the World Wide Web, from lim@csua.berkeley.edu
  -- ##
  ("www", "        $thoughts   ^__^\n         $thoughts  ($eyes)\\\\_______\n            (__)\\\\       )\\\\/\\\\\n             $tongue ||--WWW |\n                ||     ||\n"),
]

/-- All bundled cow names, in lexical order. -/
def builtinNames : List String := (builtinArt.map Prod.fst).mergeSort

private def builtinFace (name : String) (face : Face) : Face :=
  let chars := face.eyes.toList
  let initialEyes := String.ofList chars.dropLast
  let last := chars.getLast?.map String.singleton |>.getD ""
  match name with
  | "three-eyes" => { face with eyes := initialEyes ++ last ++ last }
  | "udder" => { face with eyes := initialEyes ++ " " ++ last }
  | "small" =>
      if face.eyes.isEmpty || face.eyes == "0" then { face with eyes := ".." } else face
  | _ => face

/-- Render a bundled cow, including the classic face transforms. -/
def renderBuiltin (name : String) (face : Face) (mode : BubbleMode) : Option String := do
  let key := if name.endsWith ".cow" then (name.dropEnd 4).toString else name
  let art ← builtinArt.lookup key
  (renderLegacyTemplate art (builtinFace key face) mode).toOption

end Cowsay
