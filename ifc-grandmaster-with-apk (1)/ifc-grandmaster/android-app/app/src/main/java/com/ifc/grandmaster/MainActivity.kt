package com.ifc.grandmaster

import android.Manifest
import android.content.Intent
import android.content.pm.PackageManager
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Environment
import android.provider.DocumentsContract
import android.provider.Settings
import android.text.method.ScrollingMovementMethod
import android.view.View
import android.widget.ArrayAdapter
import android.widget.ProgressBar
import android.widget.Spinner
import android.widget.TextView
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.core.app.ActivityCompat
import androidx.core.content.ContextCompat
import com.google.android.material.button.MaterialButton
import com.google.android.material.textfield.TextInputEditText
import java.io.BufferedReader
import java.io.File
import java.io.InputStreamReader
import java.util.concurrent.Executors

class MainActivity : AppCompatActivity() {

    private lateinit var btnPermission: MaterialButton
    private lateinit var etInput: TextInputEditText
    private lateinit var etOutput: TextInputEditText
    private lateinit var spThreads: Spinner
    private lateinit var btnCompress: MaterialButton
    private lateinit var btnDecompress: MaterialButton
    private lateinit var btnList: MaterialButton
    private lateinit var btnBench: MaterialButton
    private lateinit var progressBar: ProgressBar
    private lateinit var tvConsole: TextView

    private val executor = Executors.newSingleThreadExecutor()

    private val pickFileLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        uri ?: return@registerForActivityResult
        val resolved = resolveUriToPath(uri)
        if (resolved != null) {
            etInput.setText(resolved)
            suggestOutputPath(resolved)
        } else {
            appendLog("تنبيه: تعذر تحويل المسار تلقائياً، يمكنك كتابة المسار يدوياً.")
        }
    }

    private val pickFolderLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocumentTree()
    ) { uri: Uri? ->
        uri ?: return@registerForActivityResult
        val resolved = resolveTreeUriToPath(uri)
        if (resolved != null) {
            etInput.setText(resolved)
            suggestOutputPath(resolved)
        } else {
            appendLog("تنبيه: تعذر تحويل مسار المجلد تلقائياً، يمكنك كتابته يدوياً.")
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        setContentView(R.layout.activity_main)

        btnPermission = findViewById(R.id.btnPermission)
        etInput = findViewById(R.id.etInput)
        etOutput = findViewById(R.id.etOutput)
        spThreads = findViewById(R.id.spThreads)
        btnCompress = findViewById(R.id.btnCompress)
        btnDecompress = findViewById(R.id.btnDecompress)
        btnList = findViewById(R.id.btnList)
        btnBench = findViewById(R.id.btnBench)
        progressBar = findViewById(R.id.progressBar)
        tvConsole = findViewById(R.id.tvConsole)

        tvConsole.movementMethod = ScrollingMovementMethod()

        val threadOptions = listOf("Auto", "2", "4", "6", "8")
        val adapter = ArrayAdapter(
            this,
            android.R.layout.simple_spinner_dropdown_item,
            threadOptions
        )
        spThreads.adapter = adapter

        btnPermission.setOnClickListener { requestStoragePermission() }
        findViewById<MaterialButton>(R.id.btnPickFile).setOnClickListener {
            pickFileLauncher.launch(arrayOf("*/*"))
        }
        findViewById<MaterialButton>(R.id.btnPickFolder).setOnClickListener {
            pickFolderLauncher.launch(null)
        }

        btnCompress.setOnClickListener { runCommand("c") }
        btnDecompress.setOnClickListener { runCommand("d") }
        btnList.setOnClickListener { runCommand("l") }
        btnBench.setOnClickListener { runCommand("b") }

        updatePermissionUi()
    }

    override fun onResume() {
        super.onResume()
        updatePermissionUi()
    }

    private fun hasStoragePermission(): Boolean {
        return if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            Environment.isExternalStorageManager()
        } else {
            ContextCompat.checkSelfPermission(
                this,
                Manifest.permission.WRITE_EXTERNAL_STORAGE
            ) == PackageManager.PERMISSION_GRANTED
        }
    }

    private fun updatePermissionUi() {
        if (hasStoragePermission()) {
            btnPermission.text = getString(R.string.permission_ok)
            btnPermission.setTextColor(ContextCompat.getColor(this, R.color.accent_green))
        } else {
            btnPermission.text = getString(R.string.grant_permission)
            btnPermission.setTextColor(ContextCompat.getColor(this, R.color.accent_amber))
        }
    }

    private fun requestStoragePermission() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            try {
                val intent = Intent(Settings.ACTION_MANAGE_APP_ALL_FILES_ACCESS_PERMISSION).apply {
                    data = Uri.parse("package:$packageName")
                }
                startActivity(intent)
            } catch (e: Exception) {
                startActivity(Intent(Settings.ACTION_MANAGE_ALL_FILES_ACCESS_PERMISSION))
            }
        } else {
            ActivityCompat.requestPermissions(
                this,
                arrayOf(
                    Manifest.permission.READ_EXTERNAL_STORAGE,
                    Manifest.permission.WRITE_EXTERNAL_STORAGE
                ),
                1001
            )
        }
    }

    private fun resolveTreeUriToPath(uri: Uri): String? {
        return try {
            val docId = DocumentsContract.getTreeDocumentId(uri)
            val split = docId.split(":")
            if (split[0].equals("primary", ignoreCase = true)) {
                val sub = if (split.size > 1) split[1] else ""
                val root = Environment.getExternalStorageDirectory().absolutePath
                if (sub.isEmpty()) root else "$root/$sub"
            } else null
        } catch (_: Exception) {
            null
        }
    }

    private fun resolveUriToPath(uri: Uri): String? {
        return try {
            if (uri.authority == "com.android.externalstorage.documents") {
                val docId = DocumentsContract.getDocumentId(uri)
                val split = docId.split(":")
                if (split[0].equals("primary", ignoreCase = true) && split.size > 1) {
                    "${Environment.getExternalStorageDirectory().absolutePath}/${split[1]}"
                } else null
            } else null
        } catch (_: Exception) {
            null
        }
    }

    private fun suggestOutputPath(inputPath: String) {
        val f = File(inputPath)
        val downloads = File(Environment.getExternalStorageDirectory(), "Download")
        if (inputPath.lowercase().endsWith(".ifc")) {
            val restoreName = f.nameWithoutExtension.ifEmpty { "restored" }
            etOutput.setText(File(downloads, "${restoreName}_restored").absolutePath)
        } else {
            val baseName = f.name.ifEmpty { "backup" }
            etOutput.setText(File(downloads, "$baseName.ifc").absolutePath)
        }
    }

    private fun setBusy(busy: Boolean) {
        runOnUiThread {
            progressBar.visibility = if (busy) View.VISIBLE else View.GONE
            btnCompress.isEnabled = !busy
            btnDecompress.isEnabled = !busy
            btnList.isEnabled = !busy
            btnBench.isEnabled = !busy
        }
    }

    private fun clearLog(header: String) {
        runOnUiThread {
            tvConsole.text = "$header\n"
        }
    }

    private fun appendLog(line: String) {
        runOnUiThread {
            tvConsole.append("$line\n")
        }
    }

    private fun runCommand(mode: String) {
        var input = etInput.text?.toString()?.trim().orEmpty()
        var output = etOutput.text?.toString()?.trim().orEmpty()
        val threadsSel = spThreads.selectedItem?.toString() ?: "Auto"

        // Auto-select the .ifc file from the output field when tapping List or Decompress
        if ((mode == "l" || mode == "d") && !input.lowercase().endsWith(".ifc") && output.lowercase().endsWith(".ifc")) {
            val arcFile = File(output)
            if (arcFile.exists()) {
                input = output
                if (mode == "d") {
                    val base = arcFile.nameWithoutExtension.ifEmpty { "restored" }
                    output = File(arcFile.parentFile, "${base}_restored").absolutePath
                }
            }
        }

        if (input.isEmpty()) {
            appendLog("خطأ: يرجى تحديد مسار الملف أو المجلد.")
            return
        }
        if ((mode == "c" || mode == "d") && output.isEmpty()) {
            appendLog("خطأ: يرجى تحديد مسار الخرج.")
            return
        }

        val engineBinary = File(applicationInfo.nativeLibraryDir, "libifc.so")
        if (!engineBinary.exists()) {
            appendLog("خطأ: لم يتم العثور على المحرك libifc.so داخل التطبيق.")
            return
        }

        val args = mutableListOf(engineBinary.absolutePath, mode, input)
        if (mode == "c" || mode == "d") {
            args.add(output)
        }
        if ((mode == "c" || mode == "b") && threadsSel != "Auto") {
            args.add("--threads")
            args.add(threadsSel)
        }

        clearLog("▶ تشغيل: ifc ${args.drop(1).joinToString(" ")}")
        setBusy(true)

        executor.execute {
            try {
                val pb = ProcessBuilder(args)
                pb.environment()["TMPDIR"] = cacheDir.absolutePath
                pb.redirectErrorStream(true)
                val proc = pb.start()
                BufferedReader(InputStreamReader(proc.inputStream)).use { reader ->
                    var line: String?
                    while (reader.readLine().also { line = it } != null) {
                        appendLog(line!!)
                    }
                }
                val exitCode = proc.waitFor()
                if (exitCode == 0) {
                    appendLog("\n✅ اكتملت العملية بنجاح (exit 0)")
                } else {
                    appendLog("\n❌ انتهت العملية بخطأ (exit $exitCode)")
                }
            } catch (e: Exception) {
                appendLog("\n❌ استثناء أثناء التشغيل: ${e.message}")
            } finally {
                setBusy(false)
            }
        }
    }

    override fun onDestroy() {
        super.onDestroy()
        executor.shutdownNow()
    }
}