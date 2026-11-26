# 用語の機械的置換ログ(Phase 7.3)

日本語散文の中だけを文字列置換。コード片・ロール・タイトルは対象外。

実行ファイル/実行可能ファイル の本全体での出現数(置換前): 実行ファイル 3 / 実行可能ファイル 7 → 実行可能ファイルに統一

| id | 置換 | 件数 | 置換前(前後) | 置換後(前後) | source |
|---|---|--:|---|---|---|
| HelloWorld/RunningAProgram:L23 | 実行ファイル → 実行可能ファイル | 1 | 最も簡単な方法は、Lean の実行ファイルに {lit}`--run`  | 最も簡単な方法は、Lean の実行可能ファイルに {lit}`--run`  | reused |
| HelloWorld/StartingAProject:L101 | 実行ファイル → 実行可能ファイル | 1 | eeting` という名前の_実行ファイル_ | eeting` という名前の_実行可能ファイル_ | gemini-revised |
| Intro:L259 | 事務局長 → Executive Director(前後に半角スペースを補う) | 1 | ll Foundation の事務局長も務めました。本書の執筆時点で | ll Foundation の Executive Director も務めました。本書の執筆時点で | gemini-revised |
| ProgramsProofs/ArraysTermination:L355 | 停止の尺度 → 停止性の尺度 | 1 | e）と呼ばれます。Lean に停止の尺度として特定の式を使うよう指示す | e）と呼ばれます。Lean に停止性の尺度として特定の式を使うよう指示す | gemini-new |
| ProgramsProofs/InsertionSort:L64 | 実行ファイル → 実行可能ファイル | 1 | lit}`lake` を使って実行ファイルをビルドすることが重要です。 | lit}`lake` を使って実行可能ファイルをビルドすることが重要です。 | reused |

合計: 事務局長 1, 停止の尺度 1, 実行ファイル 3
