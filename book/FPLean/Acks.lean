module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.TODO"

#doc (Manual) "Acknowledgments" =>
%%%
number := false
file := "Acknowledgments"
%%%


この無料のオンライン書籍は、執筆と無償配布の費用を負担してくださった Microsoft Research の寛大な支援により実現しました。執筆の過程では、Lean 開発チームの専門知識を利用可能にしていただきました。チームには質問に答えてもらい、Lean もより使いやすくしてもらいました。特に、Leonardo de Moura はプロジェクトを立ち上げ、着手を支援してくれました。Chris Lovett は CI とデプロイの自動化を構築し、テスト読者として優れたフィードバックをくれました。Gabriel Ebner は技術レビューを担当し、Sarah Smith は事務面を円滑に支えてくれました。Vanessa Rodriguez は、ソースコードハイライト用ライブラリと特定バージョンの Safari（iOS 上）との間で生じる厄介な相互作用の診断を手伝ってくれました。

本書の執筆には、通常の勤務時間外に多くの時間を費やしました。妻の Ellie Thrane Christiansen は普段以上に家庭の切り盛りを引き受けてくれました。彼女の支えがなければ、この本は存在しえませんでした。毎週1日多く働くことは、家族にとっても簡単なことではありませんでした。執筆中に示してくれた忍耐と支援に感謝します。

Lean を取り巻くオンラインコミュニティは、技術面と精神面の両方で本プロジェクトを熱心に支援してくれました。特に Sebastian Ullrich には、Lean のメタプログラミングシステムを学ぶ際に重要な助けを得ました。エラーメッセージのテキストを CI でチェックしつつ書籍本体にも簡単に取り込める補助コードを書くためです。新しい改訂版を公開すると数時間のうちに、熱心な読者が誤りを見つけて提案を寄せ、温かい言葉を届けてくれました。特に、文体面・技術面の両方で数多くの提案をくださった以下の方々に感謝します。Arien Malec、Asta Halkjær From、Bulhwi Cha、Craig Stuntz、Daniel Fabian、Evgenia Karunus、eyelash、Floris van Doorn、František Silváši、Henrik Böving、Ian Young、Jeremy Salwen、Jireh Loreaux、Kevin Buzzard、Lars Ericson、Liu Yuxi、Mac Malone、Malcolm Langfield、Mario Carneiro、Newell Jensen、Patrick Massot、Paul Chisholm、Pietro Monticone、Tomas Puverle、Yaël Dillies、Zhiyuan Bao、Zyad Hassan の皆様です。
